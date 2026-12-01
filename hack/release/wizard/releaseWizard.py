#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Licensed to the Apache Software Foundation (ASF) under one or more
# contributor license agreements.  See the NOTICE file distributed with
# this work for additional information regarding copyright ownership.
# The ASF licenses this file to You under the Apache License, Version 2.0
# (the "License"); you may not use this file except in compliance with
# the License.  You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# This script is the Release Manager's best friend, ensuring all details of a release are handled correctly.
# It will walk you through the steps of the release process, asking for decisions or input along the way.
# CAUTION: You still need to use your head! Please read the HELP section in the main menu.
#
# Requirements:
#   Install requirements with this command:
#   pip3 install -r requirements.txt
#
# Usage:
#   releaseWizard.py [-h] [--dry-run] [--root PATH]
#
#   optional arguments:
#   -h, --help   show this help message and exit
#   --dry-run    Do not execute any commands, but echo them instead. Display
#   extra debug info
#   --root PATH  Specify different root folder than ~/.solr-operator-releases

import argparse
import contextlib
import copy
import fcntl
import io
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import textwrap
import time
import urllib
from collections import OrderedDict
from datetime import datetime
from datetime import timedelta
from datetime import timezone

try:
    import holidays
    import yaml
    from ics import Calendar, Event
    from jinja2 import Environment, Undefined
    from consolemenu import ConsoleMenu
    from consolemenu.items import FunctionItem, SubmenuItem, ExitItem
except:
    print("You lack some of the module dependencies to run this script.")
    print("Install them for %s with '%s -m pip install -r %s', and run the wizard again from the same directory."
          % (sys.executable, sys.executable, os.path.join(os.path.dirname(os.path.realpath(__file__)), 'requirements.txt')))
    print("If you are an agent, stop here and tell the release manager. Do not install anything, or set up another "
          "Python, yourself.")
    sys.exit(1)

import scriptutil
from scriptutil import BranchType, Version, download, run

editor = None


class ReadableUndefined(Undefined):
    """Custom Undefined handler that renders undefined variables as {{ varname }}

    This allows users to see which variables are not yet defined when a todo
    or command template is displayed, instead of rendering them as empty.
    """
    def __str__(self):
        return "{{ %s }}" % self._undefined_name

    def __getattr__(self, name):
        # Handle special Python attributes normally
        if name[:2] == '__':
            raise AttributeError(name)
        # Chain undefined attribute access for nested vars like {{ todo_id.var_name }}
        return ReadableUndefined(name="%s.%s" % (self._undefined_name, name))


# Edit this to add other global jinja2 variables or filters
def expand_jinja(text, vars=None):
    global_vars = OrderedDict({
        'script_version': state.script_version,
        'release_version': state.release_version,
        'release_version_underscore': state.release_version.replace('.', '_'),
        'release_date': state.get_release_date(),
        'config_path': state.config_path,
        'rc_number': state.rc_number,
        'script_branch': state.script_branch,
        'release_folder': state.get_release_folder(),
        'git_checkout_folder': state.get_git_checkout_folder(),
        'git_website_folder': state.get_website_git_folder(),
        'dist_url_base': 'https://dist.apache.org/repos/dist/dev/solr/solr-operator',
        'dist_file_path': state.get_dist_folder(),
        'rc_folder': state.get_rc_folder(),
        'rc_branch': state.get_rc_branch(),
        'release_commit_title': state.get_release_commit_title(),
        'release_branch': state.release_branch,
        'release_type': state.release_type,
        'is_feature_release': state.release_type in ['minor', 'major'],
        'release_version_major': state.release_version_major,
        'release_version_minor': state.release_version_minor,
        'release_version_bugfix': state.release_version_bugfix,
        'release_version_refguide': state.get_refguide_release() ,
        'state': state,
        'gpg_key': state.get_gpg_key(),
        'gpg_fingerprint': state.get_gpg_fingerprint(),
        'epoch': unix_time_millis(datetime.now(timezone.utc)),
        'get_next_version': state.get_next_version(),
        'get_next_major_version': state.get_next_major_version(),
        'get_next_minor_version': state.get_next_minor_version(),
        'get_next_bugfix_version': state.get_next_bugfix_version(),
        'keys_downloaded': keys_downloaded(),
        'editor': get_editor(),
        'rename_cmd': 'ren' if is_windows() else 'mv',
        'vote_close_72h': vote_close_72h_date().strftime("%Y-%m-%d %H:00 UTC"),
        'vote_close_72h_epoch': unix_time_millis(vote_close_72h_date()),
        'solr_operator_news_file': state.get_solr_operator_news_file(),
        'load_lines': load_lines,
        'home': os.path.expanduser("~")
    })
    filled = replace_templates(text)

    # These need git, the network or a calendar lookup, so only compute the ones the template uses
    lazy_vars = {
        'base_branch': state.get_base_branch_name,
        'stable_branch': state.get_stable_branch_name,
        'minor_branch': state.get_minor_branch_name,
        'current_git_rev': state.get_current_git_rev,
        'vote_close_72h_holidays': vote_close_72h_holidays,
        'latest_version': state.get_latest_version,
        'latest_lts_version': state.get_latest_lts_version,
        'main_version': state.get_main_version,
        'released_versions': state.get_released_versions,
        'released_versions_to_delete': state.get_released_versions_to_delete,
    }
    for name, fn in lazy_vars.items():
        if re.search(r'\b%s\b' % name, str(filled)):
            global_vars[name] = fn()
    global_vars.update(state.get_todo_states())
    if vars:
        global_vars.update(vars)

    try:
        env = Environment(lstrip_blocks=True, keep_trailing_newline=False, trim_blocks=True,
                          undefined=ReadableUndefined)
        env.filters['path_join'] = lambda paths: os.path.join(*paths)
        env.filters['expanduser'] = lambda path: os.path.expanduser(path)
        env.filters['formatdate'] = lambda date: (datetime.strftime(date, "%-d %B %Y") if date else "<date>" )
        template = env.from_string(str(filled), globals=global_vars)
        filled = template.render()
    except Exception as e:
        print("Exception while rendering jinja template %s: %s" % (str(filled)[:10], e))
    return filled


def replace_templates(text):
    tpl_lines = []
    for line in text.splitlines():
        if line.startswith("(( template="):
            match = re.search(r"^\(\( template=(.+?) \)\)", line)
            name = match.group(1)
            tpl_lines.append(replace_templates(templates[name].strip()))
        else:
            tpl_lines.append(line)
    return "\n".join(tpl_lines)

def getScriptVersion():
    return scriptutil.find_current_version()


def get_editor():
    global editor
    if editor is None:
      if 'EDITOR' in os.environ:
          if os.environ['EDITOR'] in ['vi', 'vim', 'nano', 'pico', 'emacs']:
              print("WARNING: You have EDITOR set to %s, which will not work when launched from this tool. Please use an editor that launches a separate window/process" % os.environ['EDITOR'])
          editor = os.environ['EDITOR']
      elif is_windows():
          editor = 'notepad.exe'
      elif is_mac():
          editor = 'open -a TextEdit'
      else:
          sys.exit("On Linux you have to set EDITOR variable to a command that will start an editor in its own window")
    return editor


def check_prerequisites(todo=None):
    if sys.version_info < (3, 11):
        sys.exit("Script requires Python v3.11 or later")
    try:
        gpg_ver = run("gpg --version").splitlines()[0]
    except:
        sys.exit("You will need gpg installed")
    if not 'GPG_TTY' in os.environ:
        print("WARNING: GPG_TTY environment variable is not set, GPG signing may not work correctly (try 'export GPG_TTY=$(tty)'")
    try:
        asciidoc_ver = run("asciidoctor -V").splitlines()[0]
    except:
        asciidoc_ver = ""
        print("WARNING: In order to export asciidoc version to HTML, you will need asciidoctor installed")
    try:
        go_ver = run("go version").splitlines()[0]
    except:
        sys.exit("You will need go installed")
    try:
        git_ver = run("git --version").splitlines()[0]
    except:
        sys.exit("You will need git installed")
    try:
        svn_ver = run("svn --version").splitlines()[0]
    except:
        sys.exit("You will need svn installed")
    if not 'EDITOR' in os.environ:
        print("WARNING: Environment variable $EDITOR not set, using %s" % get_editor())

    if todo:
        print("%s\n%s\n%s\n" % (gpg_ver, asciidoc_ver, git_ver))
    return True


epoch = datetime.fromtimestamp(0, timezone.utc)


def unix_time_millis(dt):
    return int((dt - epoch).total_seconds() * 1000.0)


def bootstrap_todos(todo_list):
    # Establish links from commands to to_do for finding todo vars
    for tg in todo_list:
        if dry_run:
            print("Group %s" % tg.id)
        for td in tg.get_todos():
            if dry_run:
                print("  Todo %s" % td.id)
            cmds = td.commands
            if cmds:
                if dry_run:
                    print("  Commands")
                cmds.todo_id = td.id
                for cmd in cmds.commands:
                    if dry_run:
                        print("    Command %s" % cmd.cmd)
                    cmd.todo_id = td.id

    print("Loaded TODO definitions from releaseWizard.yaml")
    return todo_list


def maybe_remove_rc_from_svn():
    todo = state.get_todo_by_id('import_svn')
    if todo and todo.is_done():
        print("import_svn done")
        Commands(state.get_git_checkout_folder(),
                 """Looks like you uploaded artifacts for {{ build_rc.git_rev | default("<git_rev>", True) }} to svn which needs to be removed.""",
                 [Command(
                 """svn -m "Remove cancelled Solr Operator {{ release_version }} RC{{ rc_number }}" rm {{ dist_url }}""",
                 logfile="svn_rm.log",
                 tee=True,
                 vars={
                     'dist_folder': """solr-operator-{{ release_version }}-RC{{ rc_number }}-rev{{ build_rc.git_rev | default("<git_rev>", True) }}""",
                     'dist_url': "{{ dist_url_base }}/{{ dist_folder }}"
                 }
             )],
                 enable_execute=True, confirm_each_command=False).run()


def maybe_remove_rc_branch():
    rc_branches = state.get_remote_rc_branches()
    if not rc_branches or state.rc_number not in rc_branches:
        return
    rc_branch = state.get_rc_branch()
    print("Looks like you pushed the RC branch %s, which is not needed anymore." % rc_branch)
    print("Deleting it makes GitHub Actions delete the RC Docker image %s too.\n" % get_rc_docker_image(state.rc_number))
    if ask_yes_no("Delete the RC branch %s?" % rc_branch):
        delete_remote_rc_branch(state.rc_number)


class RcCommitState(dict):
    """
    The state of build_rc, as templates see it. If the release commit is not known, e.g. because the release is continued
    on a different machine than the one that built the RC, it is looked up from the RC branch the first time it is used.
    """
    def __missing__(self, key):
        # build_rc's persist_vars are the variables derived from the release commit
        build_rc = state.get_todo_by_id('build_rc')
        if key in build_rc.persist_vars and state.ensure_rc_commit():
            return build_rc.state[key]
        raise KeyError(key)


def get_rc_docker_image(rc_number):
    return "apache/solr-operator:%s-rc%d" % (state.release_version, rc_number)


def delete_remote_rc_branch(rc_number):
    """
    Delete the RC branch of the given RC of this release from origin. Only ever deletes an RC branch: it takes an RC
    number rather than a branch name, and builds the rc/ branch name itself.
    """
    if not isinstance(rc_number, int) or isinstance(rc_number, bool) or rc_number < 1:
        raise ValueError("Not an RC number: %r" % (rc_number,))
    branch = "rc/%s-rc%d" % (state.release_version, rc_number)
    if not re.match(r'^rc/v\d+\.\d+\.\d+-rc\d+$', branch):
        raise ValueError("Refusing to delete %s, which is not an RC branch" % branch)
    cmd = ['push', 'origin', '--delete', 'refs/heads/%s' % branch]
    print("Running: git %s" % " ".join(cmd))
    if dry_run:
        print("Dry run, not deleting")
        return True
    result = subprocess.run(['git'] + cmd, cwd=state.get_git_checkout_folder())
    if result.returncode != 0:
        print("Deleting %s failed" % branch)
        return False
    return True


def maybe_undo_last_commit():
    todo = state.get_todo_by_id('build_rc')
    if todo and todo.is_done():
        print("final git commit made")
        Commands(state.get_git_checkout_folder(),
                 """Looks like you made the final local commit for the release, but you have fixes that need to be made. So we need to undo the local commit, and re-do it after the fix commits have been made.""",
                 [Command(
                     """git reset --hard HEAD^""",
                     logfile="git_commit_reset.log",
                     tee=True
                 )],
                 enable_execute=True, confirm_each_command=False).run()


# To be able to hide fields when dumping Yaml
class SecretYamlObject(yaml.YAMLObject):
    hidden_fields = []
    @classmethod
    def to_yaml(cls,dumper,data):
        print("Dumping object %s" % type(data))

        new_data = copy.deepcopy(data)
        for item in cls.hidden_fields:
            if item in new_data.__dict__:
                del new_data.__dict__[item]
        for item in data.__dict__:
            if item in new_data.__dict__ and new_data.__dict__[item] is None:
                del new_data.__dict__[item]
        return dumper.represent_yaml_object(cls.yaml_tag, new_data, cls,
                                            flow_style=cls.yaml_flow_style)


def str_presenter(dumper, data):
    if len(data.split('\n')) > 1:  # check for multiline string
        return dumper.represent_scalar('tag:yaml.org,2002:str', data, style='|')
    return dumper.represent_scalar('tag:yaml.org,2002:str', data)


class ReleaseState:
    def __init__(self, config_path, release_version, script_version):
        self.script_version = script_version
        self.config_path = config_path
        self.todo_groups = None
        self.todos = None
        self.latest_version = None
        self.previous_rcs = {}
        self.rc_number = 1
        self.start_date = unix_time_millis(datetime.now(timezone.utc))
        self.last_updated = None
        self.script_branch = run("git rev-parse --abbrev-ref HEAD").strip()
        self.released_versions = None
        self.rc_commit_lookup_failed = None
        try:
            self.script_branch_type = scriptutil.find_branch_type()
        except:
            self.script_branch_type = 'feature'
        self.set_release_version(release_version)

    def set_release_version(self, version):
        self.release_version = version
        v = Version.parse(version)
        self.release_version_major = v.major
        self.release_version_minor = v.minor
        self.release_version_bugfix = v.bugfix
        self.release_branch = "release-%s.%s" % (v.major, v.minor)
        if v.is_major_release():
            self.release_type = 'major'
        elif v.is_minor_release():
            self.release_type = 'minor'
        else:
            self.release_type = 'bugfix'

    def is_released(self):
        return self.get_todo_by_id('announce_solr_operator').is_done()

    def get_gpg_key(self):
        gpg_task = self.get_todo_by_id('gpg')
        if gpg_task.is_done():
            return gpg_task.get_state()['gpg_key']
        else:
            return None

    def get_gpg_fingerprint(self):
        gpg_task = self.get_todo_by_id('gpg')
        if gpg_task.is_done():
            return gpg_task.get_state()['gpg_fingerprint']
        else:
            return None

    def get_release_date(self):
        publish_task = self.get_todo_by_id('publish_docker_image')
        if publish_task.is_done():
            return unix_to_datetime(publish_task.get_state()['done_date'])
        else:
            return None

    def get_release_date_iso(self):
        release_date = self.get_release_date()
        if release_date is None:
            return "yyyy-mm-dd"
        else:
            return release_date.isoformat()[:10]

    def get_latest_version(self):
        if self.latest_version is None:
            versions = self.get_released_versions()
            latest = versions[0]
            for ver in versions:
                if Version.parse(ver).gt(Version.parse(latest)):
                    latest = ver
            self.latest_version = latest
            self.save()
        return state.latest_version

    def get_released_versions(self):
        if state.released_versions is None:
            releases_url = "https://projects.apache.org/json/foundation/releases.json"
            releases_str = load(releases_url, "utf-8")
            releases = json.loads(releases_str).get('solr', {})
            # Keys are on the form 'Solr-Operator-v0.9.1'. Match case insensitively, since the
            # casing used in releases.json has changed over time.
            matcher = re.compile(r'solr-operator-(v\d+\.\d+\.\d+)$', re.IGNORECASE)
            versions = [ m.group(1) for m in map(matcher.match, releases.keys()) if m ]
            if not versions:
                sys.exit("Found no released solr-operator versions in %s. Has the format of that file changed?" % releases_url)
            state.released_versions = versions
        return state.released_versions

    def get_released_versions_to_delete(self):
        versions = self.get_released_versions()
        to_keep = versions
        if state.release_type == 'major':
          to_keep = [self.release_version, self.get_latest_version()]
        if state.release_type == 'minor':
          to_keep = [self.release_version, self.get_latest_lts_version()]
        if state.release_type == 'bugfix':
          if Version.parse(state.release_version).major == Version.parse(state.get_latest_version()).major:
            to_keep = [self.release_version, self.get_latest_lts_version()]
          elif Version.parse(state.release_version).major == Version.parse(state.get_latest_lts_version()).major:
            to_keep = [self.get_latest_version(), self.release_version]
          else:
            raise Exception("Release version %s must have same major version as current minor or lts release")
        return [ver for ver in versions if ver not in to_keep]

    def get_main_version(self):
        v = Version.parse(self.get_latest_version())
        return "%s.%s.%s" % (v.major + 1, 0, 0)

    def get_latest_lts_version(self):
        return None
        versions = self.get_released_versions()
        latest = self.get_latest_version()
        lts_prefix = "%s." % (Version.parse(latest).major - 1)
        lts_versions = list(filter(lambda x: x.startswith(lts_prefix), versions))
        latest_lts = lts_versions[0]
        for ver in lts_versions:
            if Version.parse(ver).gt(Version.parse(latest_lts)):
                latest_lts = ver
        return latest_lts

    def get_wizard_branch(self):
        """The branch the wizard must run from: the release branch, or for a new major or minor version, the branch
        it is cut from until that is done"""
        if self.release_type == 'bugfix' or self.is_release_branch_cut():
            return self.release_branch
        return 'main' if self.release_type == 'major' else self.get_stable_branch_name()

    def is_release_branch_cut(self):
        create_minor_branch = self.get_todo_by_id('create_minor_branch')
        if create_minor_branch and create_minor_branch.is_done():
            return True
        return run("git branch --all --list %s '*/%s'" % (self.release_branch, self.release_branch)).strip() != ''

    def validate_branch(self):
        # Each branch carries its own wizard, and only the right one may drive a release
        wizard_branch = self.get_wizard_branch()
        if self.script_branch == wizard_branch:
            if not getScriptVersion() == self.release_version:
                print("WARNING: Expected release version %s when on branch %s, but got %s" % (
                    getScriptVersion(), self.script_branch, self.release_version))
            return
        cut = wizard_branch == self.release_branch and self.release_type != 'bugfix'
        message = "Your checkout `%s` is on %s, but release %s runs from %s%s." % (
            checkout_root(), self.script_branch, self.release_version, wizard_branch,
            ", which has now been cut" if cut else "")
        if os.environ.get('RELEASE_WIZARD_ANY_BRANCH'):
            print("WARNING: %s Continuing because RELEASE_WIZARD_ANY_BRANCH is set." % message)
            return
        switch = switch_branch_commands(wizard_branch)
        # A switch would carry local changes along into the wizard on the other branch
        dirty = run("git status --porcelain").strip() != ''
        if not agent_mode:
            raise Exception("%s %s these commands, and start the wizard again:\n%s" % (
                message, "Commit, stash or discard your local changes, then switch with" if dirty else "Switch with",
                "\n".join(switch)))
        block = ("\n\nShow the release manager this block verbatim:\n\n```sh\ncd %s\n%s\n```\n\n"
                 "These only change the branch of their checkout, not the release clone the steps work in. With the "
                 "release manager's approval, you run them, stop at the first that fails, and then run `agentic` again. "
                 "Until then, do not look at the release from this branch, not even with `--dry-run`."
                 % (checkout_root(), "\n".join(switch)))
        if dirty:
            raise Blocked(message + " It has uncommitted changes, which a switch would carry along. Ask the release "
                                    "manager to commit, stash or discard them; do not do it yourself. Then ask them "
                                    "about switching." + block)
        raise NeedsConfirmation(message + " Ask the release manager whether to switch it." + block)

    def get_base_branch_name(self):
        v = Version.parse(self.release_version)
        if v.is_major_release() :
            return 'main'
        elif v.is_minor_release():
            return self.get_stable_branch_name()
        elif v.major == Version.parse(self.get_latest_version()).major:
            return self.get_minor_branch_name()
        else:
            return self.release_branch

    def clear_rc(self):
        if ask_yes_no("Are you sure? This will clear and restart RC%s" % self.rc_number):
            maybe_remove_rc_from_svn()
            maybe_remove_rc_branch()
            dict = {}
            for g in list(filter(lambda x: x.in_rc_loop(), self.todo_groups)):
                for t in g.get_todos():
                    t.clear()
            print("Cleared RC TODO state")
            try:
                shutil.rmtree(self.get_rc_folder())
                print("Cleared folder %s" % self.get_rc_folder())
            except Exception as e:
                print("WARN: Failed to clear %s, please do it manually with higher privileges" % self.get_rc_folder())
            self.save()

    def new_rc(self):
        if ask_yes_no("Are you sure? This will abort current RC"):
            maybe_remove_rc_from_svn()
            maybe_remove_rc_branch()
            maybe_undo_last_commit()
            dict = {}
            for g in list(filter(lambda x: x.in_rc_loop(), self.todo_groups)):
                for t in g.get_todos():
                    if t.applies(self.release_type):
                        dict[t.id] = copy.deepcopy(t.state)
                        t.clear()
            self.previous_rcs["RC%d" % self.rc_number] = dict
            self.rc_number += 1
            self.save()

    def to_dict(self):
        tmp_todos = {}
        for todo_id in self.todos:
            t = self.todos[todo_id]
            tmp_todos[todo_id] = copy.deepcopy(t.state)
        dict = {
            'script_version': self.script_version,
            'release_version': self.release_version,
            'start_date': self.start_date,
            'last_updated': self.last_updated,
            'rc_number': self.rc_number,
            'script_branch': self.script_branch,
            'todos': tmp_todos,
            'previous_rcs': self.previous_rcs
        }
        if self.latest_version:
            dict['latest_version'] = self.latest_version
        return dict

    def restore_from_dict(self, dict):
        self.script_version = dict['script_version']
        assert dict['release_version'] == self.release_version
        if 'start_date' in dict:
            self.start_date = dict['start_date']
        self.last_updated = dict.get('last_updated')
        if 'latest_version' in dict:
            self.latest_version = dict['latest_version']
        else:
            self.latest_version = None
        self.rc_number = dict['rc_number']
        self.previous_rcs = copy.deepcopy(dict['previous_rcs'])
        for todo_id in dict['todos']:
            if todo_id in self.todos:
                t = self.todos[todo_id]
                for k in dict['todos'][todo_id]:
                    t.state[k] = dict['todos'][todo_id][k]
            else:
                print("Warning: Could not restore state for %s, Todo definition not found" % todo_id)

    def load(self):
        if os.path.exists(os.path.join(self.config_path, self.release_version, 'state.yaml')):
            state_file = os.path.join(self.config_path, self.release_version, 'state.yaml')
            with open(state_file, 'r') as fp:
                try:
                    dict = yaml.load(fp, Loader=yaml.Loader)
                    self.restore_from_dict(dict)
                    print("Loaded state from %s" % state_file)
                except Exception as e:
                    print("Failed to load state from %s: %s" % (state_file, e))

    def save(self):
        self.last_updated = unix_time_millis(datetime.now(timezone.utc))
        if not agent_mode:
            print("Saving")
        if not os.path.exists(os.path.join(self.config_path, self.release_version)):
            if not agent_mode:
                print("Creating folder %s" % os.path.join(self.config_path, self.release_version))
            os.makedirs(os.path.join(self.config_path, self.release_version))

        with open(os.path.join(self.config_path, self.release_version, 'state.yaml'), 'w') as fp:
            yaml.dump(self.to_dict(), fp, sort_keys=False, default_flow_style=False)

    def clear(self):
        self.previous_rcs = {}
        self.rc_number = 1
        for t_id in self.todos:
            t = self.todos[t_id]
            t.state = {}
        self.save()

    def get_rc_number(self):
        return self.rc_number

    def get_current_git_rev(self):
        try:
            return run("git rev-parse HEAD", cwd=self.get_git_checkout_folder()).strip()
        except:
            return "<git-rev>"

    def get_group_by_id(self, id):
        lst = list(filter(lambda x: x.id == id, self.todo_groups))
        if len(lst) == 1:
            return lst[0]
        else:
            return None

    def get_todo_by_id(self, id):
        lst = list(filter(lambda x: x.id == id, self.todos.values()))
        if len(lst) == 1:
            return lst[0]
        else:
            return None

    def get_todo_state_by_id(self, id):
        lst = list(filter(lambda x: x.id == id, self.todos.values()))
        if len(lst) == 1:
            return lst[0].state
        else:
            return {}

    def get_release_folder(self):
        folder = os.path.join(self.config_path, self.release_version)
        if not os.path.exists(folder):
            if not agent_mode:
                print("Creating folder %s" % folder)
            os.makedirs(folder)
        return folder

    def get_rc_branch(self):
        # The release commit of each release candidate is pushed to its own branch, which triggers the RC Docker image build
        return "rc/%s-rc%d" % (self.release_version, self.rc_number)

    def get_release_commit_title(self):
        # The title of the release commit that build_rc makes, which is checked when looking up a release commit
        return "Solr Operator %s Release" % self.release_version

    def has_release_commit_title(self, git_rev):
        return git_output(['log', '-1', '--format=%s', git_rev], self.get_git_checkout_folder()) == self.get_release_commit_title()

    def get_remote_rc_branches(self):
        """The RC branches of this release on origin, as a dict of RC number to commit, or None if they could not be listed."""
        remote_heads = git_output(['ls-remote', '--heads', 'origin', 'refs/heads/rc/%s-rc*' % self.release_version], self.get_git_checkout_folder())
        if remote_heads is None:
            print("WARNING: Could not list the RC branches on origin\n")
            return None
        rc_branches = {}
        for line in remote_heads.splitlines():
            match = re.search(r'^(\w+)\s+refs/heads/rc/%s-rc(\d+)$' % re.escape(self.release_version), line)
            if match:
                rc_branches[int(match.group(2))] = match.group(1)
        return rc_branches

    def set_rc_commit(self, build_rc, git_rev):
        # Record what build_rc persists when it has made the release commit, as defined by its vars in releaseWizard.yaml,
        # but for the given release commit rather than the checked out one
        rc_vars = build_rc.get_vars(overrides={'current_git_rev': git_rev})
        for k in build_rc.persist_vars:
            build_rc.state[k] = rc_vars[k]

    def clear_rc_commit(self, build_rc):
        for k in build_rc.persist_vars:
            build_rc.state.pop(k, None)

    def is_local_rc_commit(self, git_rev):
        """
        Whether git_rev is a release commit built on top of the release branch, as it is when build_rc has just made it.
        Only local refs are used, since this is checked right after build_rc ran.
        """
        folder = self.get_git_checkout_folder()
        parent = git_output(['rev-parse', '--verify', '--quiet', '%s^' % git_rev], folder)
        release_head = git_output(['rev-parse', '--verify', '--quiet', 'origin/%s' % self.release_branch], folder)
        return parent is not None and parent == release_head and self.has_release_commit_title(git_rev)

    def ensure_rc_commit(self):
        """
        Make sure the release commit of the current RC is known, as build_rc.git_rev.
        When the release is continued on a different machine than the one that ran build_rc, the release commit is
        looked up from the RC branch instead, which must be exactly one commit on top of the release branch.
        """
        build_rc = self.get_todo_by_id('build_rc')
        if build_rc.state.get('git_rev'):
            return True
        # Until build_rc is completed there is no release commit to look up. Undoing build_rc clears the release commit,
        # so it is recorded again, or looked up again, once build_rc is completed again.
        if not build_rc.is_done():
            return False
        # Templates are rendered often, e.g. for every menu, so a failed lookup is only retried when a step is opened
        if getattr(self, 'rc_commit_lookup_failed', None) == self.rc_number:
            return False
        git_rev = self.lookup_rc_commit()
        if not git_rev:
            self.rc_commit_lookup_failed = self.rc_number
            return False
        self.set_rc_commit(build_rc, git_rev)
        self.save()
        print("Using release commit %s from the RC branch %s\n" % (git_rev, self.get_rc_branch()))
        return True

    def lookup_rc_commit(self):
        folder = self.get_git_checkout_folder()
        rc_branch = self.get_rc_branch()
        print("The release commit for RC%d is not known on this machine, looking it up from the RC branch %s\n" % (self.rc_number, rc_branch))
        if not os.path.exists(folder):
            print("WARNING: The git checkout %s does not exist. Do the clean git clone step first.\n" % folder)
            return None

        # Another machine may have re-spun the release further than this one knows about
        rc_branches = self.get_remote_rc_branches()
        if rc_branches is None:
            return None
        rc_numbers = list(rc_branches.keys())
        if self.rc_number not in rc_numbers:
            print("WARNING: The RC branch %s does not exist on origin\n" % rc_branch)
            return None
        if max(rc_numbers) > self.rc_number:
            print("WARNING: This machine is at RC%d, but the RC branch for RC%d exists on origin. Use \"%s\" in the main menu\n"
                  "         until this machine is at the RC you are releasing, then try again.\n"
                  % (self.rc_number, max(rc_numbers), get_start_new_rc_menu_title()))
            return None

        fetched = git_output(['fetch', '--quiet', 'origin',
                              '+refs/heads/%s:refs/remotes/origin/%s' % (rc_branch, rc_branch),
                              '+refs/heads/%s:refs/remotes/origin/%s' % (self.release_branch, self.release_branch)], folder)
        if fetched is None:
            print("WARNING: Could not fetch %s and %s from origin\n" % (rc_branch, self.release_branch))
            return None
        git_rev = git_output(['rev-parse', 'refs/remotes/origin/%s' % rc_branch], folder)
        release_head = git_output(['rev-parse', 'refs/remotes/origin/%s' % self.release_branch], folder)
        parents = git_output(['rev-list', '--parents', '-n', '1', git_rev], folder).split()[1:]

        if len(parents) != 1:
            print("WARNING: The RC branch %s must be a single release commit, but %s has %d parents\n" % (rc_branch, git_rev, len(parents)))
            return None
        if parents[0] == release_head:
            print("The RC branch %s is one commit on top of %s\n" % (rc_branch, self.release_branch))
        elif git_output(['merge-base', '--is-ancestor', git_rev, release_head], folder) is not None \
                and git_output(['merge-base', '--is-ancestor', parents[0], release_head], folder) is not None:
            # The vote has passed, and the release branch was already fast-forwarded to the release commit
            print("The release commit on the RC branch %s has already been added to %s\n" % (rc_branch, self.release_branch))
        else:
            print("WARNING: The RC branch %s is not one commit on top of %s (%s).\n"
                  "         Either commits were pushed to %s after the RC was built, or the RC branch is wrong.\n"
                  % (rc_branch, self.release_branch, release_head, self.release_branch))
            return None

        # Make sure it really is a release commit for this version
        title = git_output(['log', '-1', '--format=%s', git_rev], folder)
        if title != self.get_release_commit_title():
            print("WARNING: The commit %s on %s is not a release commit, its title is '%s' rather than '%s'\n"
                  % (git_rev, rc_branch, title, self.get_release_commit_title()))
            return None
        version_go = git_output(['show', '%s:version/version.go' % git_rev], folder) or ""
        version = re.search(r'^\s*Version\s+= "(.*)"', version_go, re.MULTILINE)
        suffix = re.search(r'^\s*VersionSuffix\s+= "(.*)"', version_go, re.MULTILINE)
        if not version or version.group(1) != self.release_version or not suffix or suffix.group(1) != "":
            print("WARNING: The commit %s on %s is not a release commit for %s, its version/version.go has version '%s' and suffix '%s'\n"
                  % (git_rev, rc_branch, self.release_version, version.group(1) if version else None, suffix.group(1) if suffix else None))
            return None
        return git_rev

    def get_rc_folder(self):
        folder = os.path.join(self.get_release_folder(), "RC%d" % self.rc_number)
        if not os.path.exists(folder):
            if not agent_mode:
                print("Creating folder %s" % folder)
            os.makedirs(folder)
        return folder

    def get_dist_folder(self):
        folder = os.path.join(self.get_rc_folder(), "release-artifacts")
        return folder

    def get_git_checkout_folder(self):
        folder = os.path.join(self.get_release_folder(), "solr-operator")
        return folder

    def get_website_git_folder(self):
        folder = os.path.join(self.get_release_folder(), "solr-site")
        return folder

    def get_minor_branch_name(self):
        latest = state.get_latest_version()
        if latest is not None:
          v = Version.parse(latest)
          return "release-%s.%s" % (v.major, v.minor)
        else:
            raise Exception("Cannot find latest version")

    def get_stable_branch_name(self):
        if self.release_version_major == 0:
            #TODO: Change this when main reflects 1.0.0-prerelease
            #v = Version.parse(self.release_version)
            return "main"
        elif self.release_type == 'major':
            v = Version.parse(self.get_main_version())
        else:
            v = Version.parse(self.get_latest_version())
        return "release-%s" % v.major

    def get_next_version(self):
        if self.release_type == 'major':
            return self.get_next_major_version()
        if self.release_type == 'minor':
            return self.get_next_minor_version()
        if self.release_type == 'bugfix':
            return self.get_next_bugfix_version()

    def get_next_major_version(self):
        return "v%s.0.0" % (self.release_version_major + 1)

    def get_next_minor_version(self):
        return "v%s.%s.0" % (self.release_version_major, self.release_version_minor + 1)

    def get_next_bugfix_version(self):
        return "v%s.%s.%s" % (self.release_version_major, self.release_version_minor, self.release_version_bugfix + 1)

    def get_refguide_release(self):
        return "%s_%s" % (self.release_version_major, self.release_version_minor)

    def get_solr_operator_news_file(self):
        return os.path.join(state.get_website_git_folder(), 'content', 'solr', 'operator', 'news',
                                           "%s-%s-available.md" % (self.get_release_date_iso(), self.release_version.replace(".", "-")))

    def get_todo_states(self):
        states = {}
        if self.todos:
            for todo_id in self.todos:
                t = self.todos[todo_id]
                states[todo_id] = copy.deepcopy(t.state)
            if 'build_rc' in states:
                states['build_rc'] = RcCommitState(states['build_rc'])
        return states

    def init_todos(self, groups):
        self.todo_groups = groups
        self.todos = {}
        for g in self.todo_groups:
            for t in g.get_todos():
                self.todos[t.id] = t


class TodoGroup(SecretYamlObject):
    yaml_tag = u'!TodoGroup'
    hidden_fields = []
    def __init__(self, id, title, description, todos, is_in_rc_loop=None, depends=None):
        self.id = id
        self.title = title
        self.description = description
        self.depends = depends
        self.is_in_rc_loop = is_in_rc_loop
        self.todos = todos

    @classmethod
    def from_yaml(cls, loader, node):
        fields = loader.construct_mapping(node, deep = True)
        return TodoGroup(**fields)

    def num_done(self):
        return sum(1 for x in self.todos if x.is_done() > 0)

    def num_applies(self):
        count = sum(1 for x in self.todos if x.applies(state.release_type))
        # print("num_applies=%s" % count)
        return count

    def is_done(self):
        # print("Done=%s, applies=%s" % (self.num_done(), self.num_applies()))
        return self.num_done() >= self.num_applies()

    def get_title(self):
        # print("get_title: %s" % self.is_done())
        prefix = ""
        if self.is_done():
            prefix = "✓ "
        return "%s%s (%d/%d)" % (prefix, self.title, self.num_done(), self.num_applies())

    def get_submenu(self):
        menu = ConsoleMenu(title=self.title, subtitle=self.get_subtitle, prologue_text=self.get_description(),
                           clear_screen=False)
        menu.exit_item = CustomExitItem("Return")
        for todo in self.get_todos():
            if todo.applies(state.release_type):
                menu.append_item(todo.get_menu_item())
        return menu

    def get_menu_item(self):
        item = SubmenuItem(self.get_title, self.get_submenu())
        return item

    def get_todos(self):
        return self.todos

    def in_rc_loop(self):
        return self.is_in_rc_loop is True

    def get_description(self):
        desc = self.description
        if desc:
            return expand_jinja(desc)
        else:
            return None

    def get_subtitle(self):
        if self.depends:
            ret_str = ""
            for dep in ensure_list(self.depends):
                g = state.get_group_by_id(dep)
                if not g:
                    g = state.get_todo_by_id(dep)
                if g and not g.is_done():
                    ret_str += "NOTE: Please first complete '%s'\n" % g.title
                    return ret_str.strip()
        return None


class Todo(SecretYamlObject):
    yaml_tag = u'!Todo'
    hidden_fields = ['state']
    def __init__(self, id, title, description=None, post_description=None, done=None, types=None, links=None,
                 commands=None, user_input=None, depends=None, vars=None, asciidoc=None, persist_vars=None,
                 function=None):
        self.id = id
        self.title = title
        self.description = description
        self.asciidoc = asciidoc
        self.types = types
        self.depends = depends
        self.vars = vars
        self.persist_vars = persist_vars
        self.function = function
        self.user_input = user_input
        self.commands = commands
        self.post_description = post_description
        self.links = links
        self.state = {}

        self.set_done(done)
        if self.types:
            self.types = ensure_list(self.types)
            for t in self.types:
                if not t in ['minor', 'major', 'bugfix']:
                    sys.exit("Wrong Todo config for '%s'. Type needs to be either 'minor', 'major' or 'bugfix'" % self.id)
        if commands:
            self.commands.todo_id = self.id
            for c in commands.commands:
                c.todo_id = self.id

    @classmethod
    def from_yaml(cls, loader, node):
        fields = loader.construct_mapping(node, deep = True)
        return Todo(**fields)

    def get_vars(self, overrides=None):
        # overrides replace global template variables, e.g. current_git_rev, when evaluating the vars
        myvars = dict(overrides or {})
        if self.vars:
            for k in self.vars:
                val = self.vars[k]
                if callable(val):
                    myvars[k] = expand_jinja(val(), vars=myvars)
                else:
                    myvars[k] = expand_jinja(val, vars=myvars)
        return myvars

    def set_done(self, is_done):
        if is_done:
            self.state['done_date'] = unix_time_millis(datetime.now(timezone.utc))
            if self.persist_vars:
                for k in self.persist_vars:
                    self.state[k] = self.get_vars()[k]
        else:
            self.state.clear()
        self.state['done'] = is_done
        # build_rc records the checked out commit as the release commit. If it was marked as completed without having
        # made the release commit, e.g. when continuing the release on a different machine, that is not the release commit,
        # so it is looked up from the RC branch instead.
        if is_done and self.id == 'build_rc' and not state.is_local_rc_commit(self.state.get('git_rev', '')):
            state.clear_rc_commit(self)
            print("The checked out commit is not a release commit on top of %s, so it is not recorded as the release commit.\n" % state.release_branch)
            state.rc_commit_lookup_failed = None
            state.ensure_rc_commit()

    def applies(self, type):
        if self.types:
            return type in self.types
        return True

    def is_done(self):
        return 'done' in self.state and self.state['done'] is True

    def get_title(self):
        prefix = ""
        if self.is_done():
            prefix = "✓ "
        return expand_jinja("%s%s" % (prefix, self.title), self.get_vars_and_state())

    def display_and_confirm(self):
        try:
            if self.depends:
                ret_str = ""
                for dep in ensure_list(self.depends):
                    g = state.get_group_by_id(dep)
                    if not g:
                        g = state.get_todo_by_id(dep)
                    if not g.is_done():
                        print("This step depends on '%s'. Please complete that first\n" % g.title)
                        return
            # Opening a step tries again to look up a release commit that could not be found before
            state.rc_commit_lookup_failed = None
            desc = self.get_description()
            if desc:
                print("%s" % desc)
            try:
                if self.function and not self.is_done():
                    if not eval(self.function)(self):
                        return
            except Exception as e:
                print("Function call to %s for todo %s failed: %s" % (self.function, self.id, e))
                raise e
            if self.user_input and not self.is_done():
                ui_list = ensure_list(self.user_input)
                for ui in ui_list:
                    ui.run(self.state)
                print()
            if self.links:
                print("\nLinks:\n")
                for link in self.links:
                    print("- %s" % expand_jinja(link, self.get_vars_and_state()))
                print()
            cmds = self.get_commands()
            if cmds:
                if not self.is_done():
                    if not cmds.logs_prefix:
                        cmds.logs_prefix = self.id
                    cmds.run()
                else:
                    print("This step is already completed. You have to first set it to 'not completed' in order to execute commands again.")
                print()
            if self.post_description:
                print("%s" % self.get_post_description())
            todostate = self.get_state()
            if self.is_done() and len(todostate) > 2:
                print("Variables registered\n")
                for k in todostate:
                    if k == 'done' or k == 'done_date':
                        continue
                    print("* %s = %s" % (k, todostate[k]))
                print()
            completed = ask_yes_no("Mark task '%s' as completed?" % self.get_title())
            self.set_done(completed)
            state.save()
        except Exception as e:
            print("ERROR while executing todo %s (%s)" % (self.get_title(), e))

    def get_menu_item(self):
        return FunctionItem(self.get_title, self.display_and_confirm)

    def clone(self):
        clone = Todo(self.id, self.title, description=self.description)
        clone.state = copy.deepcopy(self.state)
        return clone

    def clear(self):
        self.state.clear()
        self.set_done(False)

    def get_state(self):
        return self.state

    def get_description(self):
        desc = self.description
        if desc:
            return expand_jinja(desc, vars=self.get_vars_and_state())
        else:
            return None

    def get_post_description(self):
        if self.post_description:
            return expand_jinja(self.post_description, vars=self.get_vars_and_state())
        else:
            return None

    def get_commands(self):
        cmds = self.commands
        return cmds

    def get_asciidoc(self):
        if self.asciidoc:
            return expand_jinja(self.asciidoc, vars=self.get_vars_and_state())
        else:
            return None

    def get_vars_and_state(self):
        d = self.get_vars().copy()
        d.update(self.get_state())
        return d


def get_release_version():
    v = str(input("Which version are you releasing? (vX.Y.Z) "))
    try:
        version = Version.parse(v)
    except:
        print("Not a valid version %s" % v)
        return get_release_version()

    return str(version)


def get_subtitle():
    applying_groups = list(filter(lambda x: x.num_applies() > 0, state.todo_groups))
    done_groups = sum(1 for x in applying_groups if x.is_done())
    return "Please complete the below checklist (Complete: %s/%s)" % (done_groups, len(applying_groups))


def get_todo_menuitem_title():
    return "Go to checklist (RC%d)" % (state.rc_number)


def get_releasing_text():
    return "Releasing the Solr Operator %s RC%d" % (state.release_version, state.rc_number)


def get_start_new_rc_menu_title():
    return "Abort RC%d and start a new RC%d" % (state.rc_number, state.rc_number + 1)


def start_new_rc():
    state.new_rc()
    print("Started RC%d" % state.rc_number)


def reset_state():
    global state
    if ask_yes_no("Are you sure? This will erase all current progress"):
        maybe_remove_rc_from_svn()
        shutil.rmtree(os.path.join(state.config_path, state.release_version))
        state.clear()


def template(name, vars=None):
    return expand_jinja(templates[name], vars=vars)


def help():
    print(template('help'))
    pause()


def ensure_list(o):
    if o is None:
        return []
    if not isinstance(o, list):
        return [o]
    else:
        return o


def open_file(filename):
    if agent_mode:
        print("File: `%s`" % filename)
        return
    print("Opening file %s" % filename)
    if platform.system().startswith("Win"):
        run("start %s" % filename)
    else:
        run("open %s" % filename)


def expand_multiline(cmd_txt, indent=0):
    return re.sub(r'  +', " %s\n    %s" % (Commands.cmd_continuation_char, " "*indent), cmd_txt)


def unix_to_datetime(unix_stamp):
    return datetime.fromtimestamp(unix_stamp / 1000, timezone.utc)


def generate_asciidoc():
    base_filename = os.path.join(state.get_release_folder(),
                                 "solr_operator_release_%s"
                                 % (state.release_version.replace(".", "_")))

    filename_adoc = "%s.adoc" % base_filename
    filename_html = "%s.html" % base_filename
    fh = open(filename_adoc, "w")

    fh.write("= Solr Operator Release %s\n\n" % state.release_version)
    fh.write("(_Generated by releaseWizard.py %s at %s_)\n\n"
             % (getScriptVersion(), datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")))
    fh.write(":numbered:\n\n")
    fh.write("%s\n\n" % template('help'))
    for group in state.todo_groups:
        if group.num_applies() == 0:
            continue
        fh.write("== %s\n\n" % group.get_title())
        fh.write("%s\n\n" % group.get_description())
        for todo in group.get_todos():
            if not todo.applies(state.release_type):
                continue
            fh.write("=== %s\n\n" % todo.get_title())
            if todo.is_done():
                fh.write("_Completed %s_\n\n" % unix_to_datetime(todo.state['done_date']).strftime(
                    "%Y-%m-%d %H:%M UTC"))
            if todo.get_asciidoc():
                fh.write("%s\n\n" % todo.get_asciidoc())
            else:
                desc = todo.get_description()
                if desc:
                    fh.write("%s\n\n" % desc)
            state_copy = copy.deepcopy(todo.state)
            state_copy.pop('done', None)
            state_copy.pop('done_date', None)
            if len(state_copy) > 0 or todo.user_input is not None:
                fh.write(".Variables collected in this step\n")
                fh.write("|===\n")
                fh.write("|Variable |Value\n")
                mykeys = set()
                for e in ensure_list(todo.user_input):
                    mykeys.add(e.name)
                for e in state_copy.keys():
                    mykeys.add(e)
                for key in mykeys:
                    val = "(not set)"
                    if key in state_copy:
                        val = state_copy[key]
                    fh.write("\n|%s\n|%s\n" % (key, val))
                fh.write("|===\n\n")
            cmds = todo.get_commands()
            if cmds:
                if cmds.commands_text:
                    fh.write("%s\n\n" % cmds.get_commands_text())
                fh.write("[source,sh]\n----\n")
                if cmds.env:
                    for key in cmds.env:
                        val = cmds.env[key]
                        if is_windows():
                            fh.write("SET %s=%s\n" % (key, val))
                        else:
                            fh.write("export %s=%s\n" % (key, val))
                fh.write(abbreviate_homedir("cd %s\n" % cmds.get_root_folder()))
                cmds2 = ensure_list(cmds.commands)
                for c in cmds2:
                    for line in c.display_cmd():
                        fh.write("%s\n" % line)
                fh.write("----\n\n")
            if todo.post_description and not todo.get_asciidoc():
                fh.write("\n%s\n\n" % todo.get_post_description())
            if todo.links:
                fh.write("Links:\n\n")
                for l in todo.links:
                    fh.write("* %s\n" % expand_jinja(l))
                fh.write("\n")

    fh.close()
    print("Wrote file %s" % os.path.join(state.get_release_folder(), filename_adoc))
    print("Running command 'asciidoctor %s'" % filename_adoc)
    run_follow("asciidoctor %s" % filename_adoc)
    if os.path.exists(filename_html):
        open_file(filename_html)
    else:
        print("Failed generating HTML version, please install asciidoctor")
    pause()


def load_rc():
    solr_operator_rc = os.path.expanduser("~/.solr_operator_rc")
    try:
        with open(solr_operator_rc, 'r') as fp:
            return json.load(fp)
    except:
        return None


def store_rc(release_root, release_version=None):
    solr_operator_rc = os.path.expanduser("~/.solr_operator_rc")
    dict = {}
    dict['root'] = release_root
    if release_version:
        dict['release_version'] = release_version
    with open(solr_operator_rc, "w") as fp:
        json.dump(dict, fp, indent=2)


def release_other_version():
    if not state.is_released():
        maybe_remove_rc_from_svn()
    store_rc(state.config_path, None)
    print("Please restart the wizard")
    sys.exit(0)

def file_to_string(filename):
    with open(filename, encoding='utf8') as f:
        return f.read().strip()

def download_keys():
    download('KEYS', "https://archive.apache.org/dist/solr/KEYS", state.config_path)

def keys_downloaded():
    return os.path.exists(os.path.join(state.config_path, "KEYS"))


def dump_yaml():
    file = open(os.path.join(script_path, "releaseWizard.yaml"), "w")
    yaml.add_representer(str, str_presenter)
    yaml.Dumper.ignore_aliases = lambda *args : True
    dump_obj = {'templates': templates,
                'groups': state.todo_groups}
    yaml.dump(dump_obj, width=180, stream=file, sort_keys=False, default_flow_style=False)


def parse_config():
    description = 'Script to guide a RM through the whole release process'
    parser = argparse.ArgumentParser(description=description, epilog="Go push that release!",
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--dry-run', dest='dry', action='store_true', default=False,
                        help='Do not execute any commands, but echo them instead. Display extra debug info')
    parser.add_argument('--init', action='store_true', default=False,
                        help='Re-initialize root and version')

    # Flags may also be given after the subcommand; SUPPRESS keeps the subparser from resetting them
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument('--dry-run', dest='dry', action='store_true', default=argparse.SUPPRESS,
                        help='Do not execute any commands, but echo them instead')
    inputs = argparse.ArgumentParser(add_help=False)
    inputs.add_argument('--input', action='append', default=[], metavar='NAME=VALUE',
                        help='Answer a user input or hook prompt (repeatable)')
    yes = argparse.ArgumentParser(add_help=False)
    yes.add_argument('--yes', action='store_true', default=False,
                     help="Answer 'yes' to the wizard's yes/no questions")
    confirmed = argparse.ArgumentParser(add_help=False)
    confirmed.add_argument('--confirmed', action='store_true', default=False,
                           help='The release manager approved the outward-facing commands of this step')

    sub = parser.add_subparsers(dest='command', metavar='<command>',
                                title='agent commands (Markdown output; run "agentic" first)')
    sub.add_parser('agentic', parents=[common], help='Print the guide for agents, with current status')
    sub.add_parser('status', parents=[common], help='Show the checklist and the next actionable todo')
    sub.add_parser('menu', parents=[common], help="The main menu, the release manager's options outside a step")
    p = sub.add_parser('show', parents=[common], help='Show everything about one todo')
    p.add_argument('todo')
    p = sub.add_parser('run', parents=[common, inputs, yes, confirmed], help="Run a todo's hook and commands")
    p.add_argument('todo')
    p.add_argument('--from', dest='start', type=int, default=1, metavar='N',
                   help='Resume at command N, skipping the hook and the commands before it')
    p.add_argument('--only', type=int, metavar='N',
                   help='Run only command N, for a todo whose commands are confirmed one at a time')
    p = sub.add_parser('done', parents=[common, inputs], help='Mark a todo as done')
    p.add_argument('todo')
    p = sub.add_parser('undone', parents=[common], help="Clear a todo's state")
    p.add_argument('todo')
    p = sub.add_parser('init', parents=[common], help='Start, or switch to, a release')
    p.add_argument('--version', required=True, help='Version to release, vX.Y.Z')
    p.add_argument('--root', help='Release root folder (default: current root, or ~/.solr-operator-releases)')
    p = sub.add_parser('rc', parents=[common, yes, confirmed], help='Manage release candidates')
    p.add_argument('action', choices=['new'], help='new: abort the current RC and start the next')
    config = parser.parse_args()

    return config


def load(urlString, encoding="utf-8"):
    try:
        content = urllib.request.urlopen(urlString).read().decode(encoding)
    except Exception as e:
        print('Retrying download of url %s after exception: %s' % (urlString, e))
        content = urllib.request.urlopen(urlString).read().decode(encoding)
    return content


def configure_pgp(gpg_todo):
    print("Based on your Apache ID we'll lookup your key online\n"
          "and through this complete the 'gpg' prerequisite task.\n")
    gpg_state = gpg_todo.get_state()
    id = ask_input('apache_id', "Please enter your Apache id: (ENTER=skip)")
    if id.strip() == '':
        return False
    key_url = "https://home.apache.org/keys/committer/%s.asc" % id.strip()
    committer_key = load(key_url)
    lines = committer_key.splitlines()
    keyid_linenum = None
    for idx, line in enumerate(lines):
        if line == 'ASF ID: %s' % id:
            keyid_linenum = idx+1
            break
    if keyid_linenum:
        keyid_line = lines[keyid_linenum]
        assert keyid_line.startswith('LDAP PGP key: ')
        gpg_fingerprint = keyid_line[14:].replace(" ", "")
        gpg_id = gpg_fingerprint[-8:]

        print("Found gpg key id %s on file at Apache (%s)" % (gpg_id, key_url))
    else:
        print(textwrap.dedent("""\
            Could not find your GPG key from Apache servers.
            Please make sure you have registered your key ID in
            id.apache.org, see links for more info."""))
        gpg_fingerprint = ask_input('gpg_fingerprint', "Enter your full key fingerprint manually (ENTER=skip):")

        if gpg_fingerprint.strip() == '':
            return False
        elif len(gpg_fingerprint) != 40:
            print("gpg fingerprint must be the full 40 characters of your key")
        gpg_fingerprint = gpg_fingerprint.upper()
        gpg_id = gpg_fingerprint[-8:]
    try:
        res = run("gpg --list-secret-keys %s" % gpg_fingerprint)
        print("Found key %s on your private gpg keychain" % gpg_id)
        # Check rsa and key length >= 4096
        match = re.search(r'^sec#? +((rsa|dsa)(\d{4})) ', res)
        type = "(unknown)"
        length = -1
        if match:
            type = match.group(2)
            length = int(match.group(3))
        else:
            match = re.search(r'^sec#? +((\d{4})([DR])/.*?) ', res)
            if match:
                type = 'rsa' if match.group(3) == 'R' else 'dsa'
                length = int(match.group(2))
            else:
                print("Could not determine type and key size for your key")
                print("%s" % res)
                if not ask_yes_no("Is your key of type RSA and size >= 2048 (ideally 4096)? "):
                    print("Sorry, please generate a new key, add to KEYS and register with id.apache.org")
                    return False
        if not type == 'rsa':
            print("We strongly recommend RSA type key, your is '%s'. Consider generating a new key." % type.upper())
        if length < 2048:
            print("Your key has key length of %s. Cannot use < 2048, please generate a new key before doing the release" % length)
            return False
        if length < 4096:
            print("Your key length is < 4096, Please generate a stronger key.")
            print("Alternatively, follow instructions in https://infra.apache.org/release-signing.html#note")
            if not ask_yes_no("Have you configured your gpg to avoid SHA-1?"):
                print("Please either generate a strong key or reconfigure your client")
                return False
        print("Validated that your key is of type RSA and has a length >= 2048 (%s)" % length)
    except:
        print(textwrap.dedent("""\
            Key not found on your private gpg keychain. In order to sign the release you'll
            need to fix this, then try again"""))
        return False
    try:
        lines = run("gpg --check-signatures %s" % gpg_fingerprint).splitlines()
        sigs = 0
        apache_sigs = 0
        for line in lines:
            if line.startswith("sig") and not gpg_id in line:
                sigs += 1
                if '@apache.org' in line:
                    apache_sigs += 1
        print("Your key has %s signatures, of which %s are by committers (@apache.org address)" % (sigs, apache_sigs))
        if apache_sigs < 1:
            print(textwrap.dedent("""\
                Your key is not signed by any other committer. 
                Please review https://infra.apache.org/openpgp.html#apache-wot
                and make sure to get your key signed until next time.
                You may want to run 'gpg --refresh-keys' to refresh your keychain."""))
        uses_apacheid = is_code_signing_key = False
        for line in lines:
            if line.startswith("uid") and "%s@apache" % id in line:
                uses_apacheid = True
                if 'CODE SIGNING KEY' in line.upper():
                    is_code_signing_key = True
        if not uses_apacheid:
            print("WARNING: Your key should use your apache-id email address, see https://infra.apache.org/release-signing.html#user-id")
        if not is_code_signing_key:
            print("WARNING: You code signing key should be labeled 'CODE SIGNING KEY', see https://infra.apache.org/release-signing.html#key-comment")
    except Exception as e:
        print("Could not check signatures of your key: %s" % e)

    download_keys()
    keys_text = file_to_string(os.path.join(state.config_path, "KEYS"))
    if gpg_id in keys_text or "%s %s" % (gpg_id[:4], gpg_id[-4:]) in keys_text:
        print("Found your key ID in official KEYS file. KEYS file is not cached locally.")
    else:
        print(textwrap.dedent("""\
            Could not find your key ID in official KEYS file.
            Please make sure it is added to https://dist.apache.org/repos/dist/release/solr/KEYS
            and committed to svn. Then re-try this initialization"""))
        if not ask_yes_no("Do you want to continue without fixing KEYS file? (not recommended) "):
            return False

    gpg_state['apache_id'] = id
    gpg_state['gpg_fingerprint'] = gpg_fingerprint
    gpg_state['gpg_key'] = gpg_id
    return True


def pause(fun=None):
    if fun:
        fun()
    input("\nPress ENTER to continue...")


# See https://pypi.org/project/console-menu/ for docs
class CustomExitItem(ExitItem):
    def show(self, index, available_width=None):
        return super(CustomExitItem, self).show(index, available_width)

    def get_return(self):
        return ""


# Commands that publish outside the RM's machine; agent mode refuses to run them without --confirmed
OUTWARD_PATTERNS = [
    r'\bgit\b.*\bpush\b',
    r'\bsvn\b.*\b(commit|ci|import|mkdir|rm|delete|remove|move|mv|copy|cp)\b',
    r'(^|\s)--push\b',
    r'\b(docker|helm)\s+push\b',
    r'\bupload_\w+\.sh\b',
    r'\bgh\s+(pr|release|issue)\b',
]

# Hooks that push to or delete from origin themselves, so OUTWARD_PATTERNS cannot see them
OUTWARD_HOOKS = {
    'push_rc_branch': 'pushes the RC branch to origin, which publishes the RC Docker image',
    'delete_rc_branches': 'deletes the RC branches on origin, and with them the RC Docker images',
}

# Prompts asked by Python hooks rather than by !UserInput, so that 'show' can list them
HOOK_INPUTS = {
    'configure_pgp': [('apache_id', 'Your Apache id'),
                      ('gpg_fingerprint', 'Full 40 character key fingerprint, only asked if not found at Apache')],
}

AGENT_STALE_DAYS = 30


def agent_main(c):
    global agent_mode, agent_yes, agent_inputs, dry_run
    agent_mode = True
    # Agents often pipe the output through head; exit quietly when the pipe closes
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    dry_run = c.dry
    agent_yes = getattr(c, 'yes', False)
    commands = {'agentic': cmd_agentic, 'status': cmd_status, 'menu': cmd_menu, 'show': cmd_show, 'run': cmd_run,
                'done': cmd_done, 'undone': cmd_undone, 'init': cmd_init, 'rc': cmd_rc}
    try:
        agent_inputs = parse_inputs(getattr(c, 'input', []))
        return commands[c.command](c) or 0
    except AgentStop as e:
        print_stop(e)
        return e.exit_code


def print_stop(e):
    print("\n## ⛔ %s\n\n%s\n" % (e.heading, e.message))
    for item in e.items:
        print("- %s" % item)
    print("\nExit code: %d" % e.exit_code)


def parse_inputs(pairs):
    res = {}
    for pair in pairs:
        if '=' not in pair:
            raise AgentStop("`--input` takes NAME=VALUE, got `%s`." % pair)
        k, v = pair.split('=', 1)
        res[k.strip()] = v
    return res


def agent_setup(release_root, release_version, check_tools=False):
    # The setup chatter is meant for the TUI; keep only its warnings
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            if check_tools:
                check_prerequisites()
            load_release(release_root, release_version)
    finally:
        for line in buf.getvalue().splitlines():
            if 'WARN' in line.upper():
                print("> %s" % line.strip())


def agent_load(check_tools=False):
    conf = load_rc()
    if not conf or 'release_version' not in conf:
        raise Blocked("No release is configured. Ask the release manager which version to release, "
                      "then run `init --version vX.Y.Z`.")
    agent_setup(conf['root'], conf['release_version'], check_tools)


def require_todo(todo_id):
    todo = state.get_todo_by_id(todo_id)
    if not todo:
        raise AgentStop("Unknown todo `%s`. Run `status` to list the todo ids." % todo_id)
    if not todo.applies(state.release_type):
        raise Blocked("Todo `%s` does not apply to a %s release." % (todo_id, state.release_type))
    return todo


def group_of(todo):
    for g in state.todo_groups:
        if todo in g.get_todos():
            return g
    return None


def plain_title(todo):
    return expand_jinja(todo.title, todo.get_vars_and_state())


def applying_groups():
    return [g for g in state.todo_groups if g.num_applies() > 0]


def step_label(todo):
    """The step's number, id and title, which an agent repeats verbatim to the release manager"""
    g = group_of(todo)
    todos = [t for t in g.get_todos() if t.applies(state.release_type)]
    number = "%d.%d" % (applying_groups().index(g) + 1, todos.index(todo) + 1) if todo in todos else "-"
    return "Step %s `%s`: %s" % (number, todo.id, plain_title(todo))


def unmet_deps(todo):
    unmet = []
    g = group_of(todo)
    for dep in ensure_list(todo.depends) + ensure_list(g.depends if g else None):
        d = state.get_group_by_id(dep) or state.get_todo_by_id(dep)
        if d is None or (isinstance(d, Todo) and not d.applies(state.release_type)):
            continue
        if not d.is_done():
            unmet.append(dep)
    return unmet


def next_todo():
    for g in state.todo_groups:
        for t in g.get_todos():
            if t.applies(state.release_type) and not t.is_done() and not unmet_deps(t):
                return t
    return None


def outward_commands(todo, start=1, end=None):
    # The hook runs before the commands, so only when starting at the first
    hook = ["hook %s: %s" % (todo.function, OUTWARD_HOOKS[todo.function])] \
        if todo.function in OUTWARD_HOOKS and start == 1 else []
    cmds = todo.get_commands()
    if not cmds:
        return hook
    return hook + [c.get_cmd() for c in ensure_list(cmds.commands)[start - 1:end]
                   if is_outward(c)]


def is_outward(cmd):
    return any(re.search(p, cmd.get_cmd(), re.S) for p in OUTWARD_PATTERNS)


def apply_inputs(todo):
    missing = ["`%s`: %s" % (ui.name, ui.prompt) for ui in ensure_list(todo.user_input)
               if ui.name not in agent_inputs and ui.name not in todo.state]
    if missing:
        raise NeedsInput("Ask the release manager for these values, then re-run with `--input NAME=VALUE` for each.",
                         missing)
    for ui in ensure_list(todo.user_input):
        if ui.name in agent_inputs:
            ui.run(todo.state)


def fmt_time(millis):
    return unix_to_datetime(millis).strftime("%Y-%m-%d %H:%M UTC")


def last_updated_millis():
    if state.last_updated:
        return state.last_updated
    state_file = os.path.join(state.config_path, state.release_version, 'state.yaml')
    if os.path.exists(state_file):
        return int(os.path.getmtime(state_file) * 1000)
    return None


def age_days(millis):
    return (datetime.now(timezone.utc) - unix_to_datetime(millis)).days


def print_recorded(todo):
    recorded = {k: v for k, v in todo.get_state().items() if k not in ['done', 'done_date']}
    if recorded:
        print("\n## Recorded values\n")
        for k in recorded:
            print("- `%s` = %s" % (k, recorded[k]))


def print_next():
    t = next_todo()
    if t:
        print("%s (group `%s`). Run `show %s` next." % (step_label(t), group_of(t).id, t.id))
    elif state.is_released():
        print("None, the release is announced and complete.")
    else:
        print("None, every remaining todo is blocked by a dependency.")


def print_status(level=1, compact=False):
    h = "#" * level
    print("%s Solr Operator %s, RC%d\n" % (h, state.release_version, state.rc_number))
    print("- Release type: %s" % state.release_type)
    print("- Release folder: `%s`" % state.get_release_folder())
    updated = last_updated_millis()
    if updated:
        print("- Last updated: %s (%d days ago)" % (fmt_time(updated), age_days(updated)))
    if dry_run:
        print("- Dry run: this call has `--dry-run`, so commands are echoed, not executed")
    applying = applying_groups()
    print("- Progress: %d/%d groups done" % (sum(1 for g in applying if g.is_done()), len(applying)))
    print("\n%s# Next actionable todo\n" % h)
    print_next()
    print("\n%s# Checklist" % h)
    current = next((g for g in applying if not g.is_done()), None)
    if compact:
        print("\nOnly the current group is listed in full. Run `status` for every todo.")
    for g in applying:
        summary = "%d. %s%s (`%s`, %d/%d)" % (applying.index(g) + 1, "✓ " if g.is_done() else "", g.title, g.id,
                                              g.num_done(), g.num_applies())
        if compact and g is not current:
            print("- %s" % summary)
            continue
        print("\n%s## %s\n" % (h, summary))
        for t in g.get_todos():
            if not t.applies(state.release_type):
                continue
            line = "- [%s] %s" % ("x" if t.is_done() else " ", step_label(t))
            unmet = unmet_deps(t)
            if unmet and not t.is_done():
                line += " (blocked by %s)" % ", ".join("`%s`" % d for d in unmet)
            print(line)
        if compact:
            print()


def cmd_agentic(c):
    # Some agents only see the start of a long output, so the verdict goes first and the length is stated
    y = yaml.load(open(os.path.join(script_path, "releaseWizard.yaml"), "r"), Loader=yaml.Loader)
    buf = io.StringIO()
    stop = None
    with contextlib.redirect_stdout(buf):
        try:
            verdict = print_agentic_status()
        except AgentStop as e:
            stop = e
            # Spelled out in full, as this output often reaches the agent through a pipe, without the exit code
            verdict = "%s (exit code %d). %s See the end of this output for what to do." % (
                e.heading.lower(), e.exit_code, re.split(r'(?<=\.)\s', e.message, maxsplit=1)[0])
            print_stop(e)
    guide = y['templates']['agentic'].rstrip().replace('@STATE@', state_file_path()).replace('@CHECKOUT@', checkout_root()).replace('@WIZARD@ <command>', wizard_command() + ' <command>' + (' --dry-run' if dry_run else ''))
    body = "%s\n\n---\n\n# Current status\n\n%s" % (guide, buf.getvalue().strip())
    header = ["**Working directory: `%s`.** It must be the directory the release manager started you in. If you "
              "changed directory before running this, ignore everything below, go back to that directory, and run "
              "`%s agentic` there." % (os.getcwd(), os.path.abspath(sys.argv[0])), "",
              mode_line(), "", "**Verdict: %s**" % verdict, ""]
    total = len(header) + 2 + len(body.splitlines())
    print("\n".join(header))
    print("This output is %d lines. Read all of it; if your tool shortened it, save it to a file and read that.\n"
          % total)
    print(body)
    return stop.exit_code if stop else 0


def state_file_path():
    conf = load_rc() or {}
    root = conf.get('root') or os.path.expanduser("~/.solr-operator-releases")
    path = os.path.join(root, conf.get('release_version', '<version>'), 'state.yaml')
    home = os.path.expanduser('~')
    return "$HOME" + path[len(home):] if path.startswith(home + os.sep) else path


def mode_line():
    if dry_run:
        return ("**Mode: dry run**, because the release manager started you with `--dry-run`. Pass `--dry-run` on "
                "every call, so that commands are echoed instead of run. Do not ask about it.")
    return ("**Mode: real release.** Commands run for real and publish. The release manager chose this when starting "
            "you, so do not ask about a dry run.")


def print_agentic_status():
    conf = load_rc()
    if not conf or 'release_version' not in conf:
        return "no release is configured. Ask the release manager which version to release."
    agent_setup(conf['root'], conf['release_version'])
    updated = last_updated_millis()
    if state.is_released():
        verdict = "release %s is complete. Ask the release manager which version to release next." % state.release_version
    elif updated is None:
        verdict = "release %s is configured but not started. Confirm the version with the release manager." % state.release_version
    elif age_days(updated) > AGENT_STALE_DAYS:
        verdict = ("release %s was last updated %d days ago and looks abandoned. Ask the release manager whether to "
                   "resume it or start a new release." % (state.release_version, age_days(updated)))
    else:
        verdict = "release %s is in progress. Summarize it for the release manager and continue." % state.release_version
    print_status(level=2, compact=True)
    return verdict


def cmd_status(c):
    agent_load()
    print_status()


def todo_questions(todo, after_command=None):
    """The questions the interactive wizard asks for a todo, in its order, as (question, [(answer, action)])"""
    run_cmd = "`run %s`" % todo.id
    questions = []
    if todo.is_done():
        return [("Mark task '%s' as completed? (y/n)" % plain_title(todo),
                 [("y", "nothing, it stays done"), ("n", "`undone %s`" % todo.id)])]
    cmds = todo.get_commands()
    commands = ensure_list(cmds.commands) if cmds else []
    runs = cmds and cmds.enable_execute is not False
    per_command = runs and len(commands) > 1 and cmds.confirm_each_command is not False
    if after_command is None:
        prompts = HOOK_INPUTS.get(todo.function, []) + [(ui.name, ui.prompt) for ui in ensure_list(todo.user_input)]
        for name, prompt in prompts:
            if name not in todo.state:
                questions.append(("%s :" % prompt, [("the value", "pass `--input %s=<value>` to `run` or `done`" % name)]))
        if runs:
            questions.append(("Do you want me to run these commands now? (y/n)",
                              [("y", "go on to the next question" if per_command else
                                "%s%s, which this answer approves" % (run_cmd, flags_for(commands)))
                               , ("n", "skip to the last question")]))
            for f in ensure_list(cmds.get_remove_files()) if cmds.remove_files else []:
                path = os.path.join(cmds.get_root_folder(), f)
                if os.path.exists(path):
                    questions.append(("%s %s already exists. Shall I remove it now? (y/n)" % (
                        "File" if os.path.isfile(path) else "Folder", path),
                        [("y", "add `--yes` to the `run` of the first command"),
                         ("n", "do not run the commands, as they need it gone; skip to the last question")]))
    if per_command:
        root = cmds.get_root_folder()
        for index, cmd in enumerate(commands, 1):
            if after_command is not None and index <= after_command:
                continue
            cwd = os.path.join(root, cmd.cwd) if cmd.cwd else root
            questions.append(("Shall I run '%s' in folder '%s' (y/n)" % (cmd.get_cmd(), cwd),
                              [("y", "`run %s --only %d%s`, which this answer approves" % (
                                  todo.id, index, " --confirmed" if is_outward(cmd) else "")),
                               ("n", "skip it and go on to the next question")]))
    questions.append(mark_done_question(todo))
    return questions


def flags_for(commands):
    return " --confirmed" if any(is_outward(cmd) for cmd in commands) else ""


def mark_done_question(todo):
    return ("Mark task '%s' as completed? (y/n)" % plain_title(todo),
            [("y", "`done %s`, with any `--input` values" % todo.id), ("n", "leave it not done")])


def print_questions(todo, questions):
    print("\n## Ask the release manager\n")
    print("Ask these one at a time, in this order, as the interactive wizard does. End your message with the "
          "question word for word, and nothing after it. Then do what the answer says:\n")
    for number, (question, answers) in enumerate(questions, 1):
        print("%d. `%s`" % (number, question))
        for answer, action in answers:
            print("   - %s: %s" % (answer, action))


def print_menu_reminder(next_id):
    print("\n## Next\n")
    print("Go straight on to `show %s`, without asking. As this step is complete, put this line under that step's "
          "first question, word for word, so the release manager can also answer `M` for the main menu, which is "
          "`menu`, or `E` to exit:\n\n`M) Main menu  E) Exit`" % next_id)


def cmd_menu(c):
    agent_load()
    print("# Main menu: release %s, RC%d\n" % (state.release_version, state.rc_number))
    print("Show the release manager this menu verbatim, as the last thing in your message:\n")
    t = next_todo()
    options = []
    if t:
        options.append(("C", "Continue with %s" % step_label(t).replace('`', ''), "`show %s`" % t.id))
    options += [
        ("L", "List all steps", "`status`"),
        ("S", "Show a step", "ask which step, then `show <todo>`"),
        ("R", "Start RC%d, which aborts RC%d" % (state.rc_number + 1, state.rc_number),
         "`rc new`, and ask the questions it stops with"),
        ("V", "Start the release of a different version", "ask for the version, then `init --version vX.Y.Z`"),
        ("E", "Exit", "stop, and tell the release manager that `agentic` resumes the release"),
    ]
    print("```")
    for key, label, _ in options:
        print("%s) %s" % (key, label))
    print("```\n")
    print("Then do what the answer says:\n")
    for key, _, action in options:
        print("- %s: %s" % (key, action))
    print("\nClearing the RC or all release state is only in the interactive wizard, `%s` without arguments." %
          wizard_command())


def cmd_show(c):
    agent_load()
    todo = require_todo(c.todo)
    g = group_of(todo)
    print("# %s\n" % step_label(todo))
    print("- Group: `%s` (%s)" % (g.id, g.title))
    print("- Status: %s" % ("done %s" % fmt_time(todo.state['done_date']) if todo.is_done() else "not done"))
    unmet = unmet_deps(todo)
    if unmet:
        print("- Blocked by: %s" % ", ".join("`%s`" % d for d in unmet))
    desc = todo.get_description()
    if desc:
        print("\n## Description\n\n%s" % desc.strip())
    inputs = [(ui.name, ui.prompt) for ui in ensure_list(todo.user_input)] + HOOK_INPUTS.get(todo.function, [])
    if inputs:
        print("\n## Inputs\n")
        for name, prompt in inputs:
            recorded = " (recorded: %s)" % todo.state[name] if name in todo.state else ""
            print("- `%s`: %s%s" % (name, prompt, recorded))
    if todo.function:
        print("\n## Hook\n\n`run` calls `%s`." % todo.function)
        if todo.function in OUTWARD_HOOKS:
            print("It %s, so `run` needs `--confirmed`." % OUTWARD_HOOKS[todo.function])
    cmds = todo.get_commands()
    if cmds:
        print("\n## Commands\n")
        if cmds.commands_text:
            print("%s\n" % cmds.get_commands_text().strip())
        commands = ensure_list(cmds.commands)
        print("Show the release manager this block verbatim:\n")
        print("```sh")
        for key in cmds.env or {}:
            print("export %s=%s" % (key, cmds.jinjaify(cmds.env[key])))
        print(abbreviate_homedir("cd %s" % cmds.get_root_folder()))
        for cmd in commands:
            for line in cmd.display_cmd():
                print(line)
        print("```")
        if cmds.run_text and cmds.enable_execute is not False:
            print("\n%s" % cmds.get_run_text().strip())
        if len(commands) > 1:
            # Numbered outside the block, which the release manager sees as is
            print("\nFor `run --from N`, the commands are numbered:\n")
            for index, cmd in enumerate(commands, 1):
                cmd_lines = cmd.get_cmd().strip().splitlines()
                print("%d. `%s`%s" % (index, cmd_lines[0].strip(), " ..." if len(cmd_lines) > 1 else ""))
        outward = outward_commands(todo)
        if outward:
            print("\nOutward-facing, so `run` needs `--confirmed`:\n")
            for o in outward:
                print("- `%s`" % o)
        if cmds.enable_execute is False:
            print("\nThe wizard does not run these; the release manager runs them.")
    if todo.links:
        print("\n## Links\n")
        for link in todo.links:
            print("- %s" % expand_jinja(link, todo.get_vars_and_state()))
    post = todo.get_post_description()
    if post:
        print("\n## After running\n\n%s" % post.strip())
    print_recorded(todo)
    if unmet:
        print("\nThis step depends on %s. Complete that first." % ", ".join("`%s`" % d for d in unmet))
        return
    print_questions(todo, todo_questions(todo))


def cmd_run(c):
    agent_load(check_tools=True)
    todo = require_todo(c.todo)
    if todo.is_done():
        raise Blocked("`%s` is already done. Run `undone %s` first to run it again." % (todo.id, todo.id))
    unmet = unmet_deps(todo)
    if unmet:
        raise Blocked("`%s` depends on todos that are not done yet." % todo.id, ["`%s`" % d for d in unmet])
    cmds = todo.get_commands()
    count = len(ensure_list(cmds.commands)) if cmds else 0
    end = None
    if c.only:
        if not 1 <= c.only <= count:
            raise AgentStop("`--only` must be between 1 and %d for `%s`." % (count, todo.id))
        c.start = end = c.only
    if c.start != 1 and not 1 <= c.start <= count:
        raise AgentStop("`--from` must be between 1 and %d for `%s`." % (count, todo.id))
    outward = outward_commands(todo, c.start, end)
    if outward and not c.confirmed:
        raise NeedsConfirmation("These commands publish outside this machine and cannot be undone. Show them to the "
                                "release manager, and re-run with `--confirmed` only after they approve this step.",
                                ["`%s`" % o for o in outward])
    apply_inputs(todo)
    print("# Running %s\n" % step_label(todo))
    if dry_run:
        print("Dry run: commands are echoed, not executed.\n")
    if todo.function and c.start == 1:
        print("## Hook `%s`\n" % todo.function)
        if not eval(todo.function)(todo):
            raise Failed("Hook `%s` did not complete, see its output above." % todo.function)
    success = True
    if cmds:
        print("\n## Commands\n")
        if end:
            print("Running only command %d of %d.\n" % (end, count))
        elif c.start > 1:
            print("Resuming at command %d of %d.\n" % (c.start, count))
        if not cmds.logs_prefix:
            cmds.logs_prefix = todo.id
        success = cmds.run(start=c.start, end=end)
    state.save()
    if success is False:
        resume = ""
        if end:
            resume = " Once it is fixed, run it again with `run %s --only %d`." % (todo.id, end)
        elif cmds.failed_index and count > 1:
            resume = (" Command [%d] of %d failed; commands before it succeeded. Once it is fixed, "
                      "resume with `run %s --from %d`, unless the fix means starting over."
                      % (cmds.failed_index, count, todo.id, cmds.failed_index))
        raise Failed("A command failed.%s Read the log tail above; full logs are under `%s`."
                     % (resume, os.path.join(state.get_rc_folder(), 'logs')))
    if end and end < count:
        print_questions(todo, todo_questions(todo, after_command=end))
        return
    post = todo.get_post_description()
    if post:
        print("\n## After running\n\n%s" % post.strip())
    print_recorded(todo)
    print_questions(todo, [mark_done_question(todo)])


def cmd_done(c):
    agent_load()
    todo = require_todo(c.todo)
    if not todo.is_done():
        unmet = unmet_deps(todo)
        if unmet:
            raise Blocked("`%s` depends on todos that are not done yet." % todo.id, ["`%s`" % d for d in unmet])
        apply_inputs(todo)
        todo.set_done(True)
        state.save()
    print("# ✓ %s" % step_label(todo))
    print_recorded(todo)
    print("\n## Next actionable todo\n")
    print_next()
    t = next_todo()
    if t and t is not todo:
        print_menu_reminder(t.id)


def cmd_undone(c):
    agent_load()
    todo = require_todo(c.todo)
    todo.set_done(False)
    state.save()
    print("# `%s` is not done, its recorded values are cleared" % todo.id)


def cmd_init(c):
    try:
        version = str(Version.parse(c.version))
    except Exception:
        raise AgentStop("Not a valid version `%s`, expected vX.Y.Z." % c.version)
    conf = load_rc() or {}
    root = os.path.abspath(os.path.expanduser(c.root or conf.get('root') or "~/.solr-operator-releases"))
    if os.path.exists(root) and (not os.path.isdir(root) or not os.access(root, os.W_OK)):
        raise AgentStop("Root `%s` exists but is not a writable directory." % root)
    os.makedirs(root, exist_ok=True)
    store_rc(root, version)
    agent_setup(root, version, check_tools=True)
    state.save()
    print_status()


def cmd_rc(c):
    agent_load()
    import_svn = state.get_todo_by_id('import_svn')
    if import_svn and import_svn.is_done() and not c.confirmed:
        raise NeedsConfirmation("RC%d was uploaded to the Apache dist svn area, and starting a new RC deletes it there. "
                                "Ask the release manager, and re-run with `--confirmed` if they approve." % state.rc_number)
    rc_branches = state.get_remote_rc_branches() if not c.confirmed else None
    if rc_branches and state.rc_number in rc_branches:
        raise NeedsConfirmation("The RC branch %s is on origin, and starting a new RC deletes it there, and with it the "
                                "RC Docker image %s. Ask the release manager, and re-run with `--confirmed` if they "
                                "approve." % (state.get_rc_branch(), get_rc_docker_image(state.rc_number)))
    if not c.yes:
        build_rc = state.get_todo_by_id('build_rc')
        reset = " It also runs `git reset --hard HEAD^` in the release checkout to drop the release commit." \
            if build_rc and build_rc.is_done() else ""
        raise NeedsConfirmation("This aborts RC%d.%s Ask the release manager, and re-run with `--yes` if they agree."
                                % (state.rc_number, reset))
    state.new_rc()
    print("# Started RC%d\n" % state.rc_number)
    print_next()


def apache_remote():
    for line in run("git remote -v").splitlines():
        name, url = line.split()[:2]
        if re.search(r'(apache/solr-operator|asf/solr-operator)(\.git)?/?$', url):
            return name
    return None


def switch_branch_commands(branch):
    remote = apache_remote() or '<apache-remote>'
    has_local = run("git branch --list %s" % branch).strip() != ''
    return ["git fetch %s" % remote,
            "git switch %s" % branch if has_local else "git switch -c %s --track %s/%s" % (branch, remote, branch),
            "git merge --ff-only %s/%s" % (remote, branch)]


def load_release(release_root, release_version):
    global state
    global templates
    y = yaml.load(open(os.path.join(script_path, "releaseWizard.yaml"), "r"), Loader=yaml.Loader)
    templates = y.get('templates')
    todo_list = y.get('groups')
    state = ReleaseState(release_root, release_version, getScriptVersion())
    state.init_todos(bootstrap_todos(todo_list))
    state.load()
    state.validate_branch()


def main():
    global state
    global dry_run
    global templates

    c = parse_config()
    check_checkout()
    if c.command:
        sys.exit(agent_main(c))
    print("Solr Operator releaseWizard %s" % getScriptVersion())

    try:
        ConsoleMenu(clear_screen=True)
    except Exception as e:
        sys.exit("You need to install the 'console-menu' package for the Wizard to function. Please run 'pip3 "
                 "install -r requirements.txt'")
    if c.dry:
        print("Entering dry-run mode where all commands will be echoed instead of executed")
        dry_run = True

    release_root = os.path.expanduser("~/.solr-operator-releases")
    if not load_rc() or c.init:
        print("Initializing")
        dir_ok = False
        root = str(input("Choose root folder: [~/.solr-operator-releases] "))
        if os.path.exists(root) and (not os.path.isdir(root) or not os.access(root, os.W_OK)):
            sys.exit("Root %s exists but is not a directory or is not writable" % root)
        if not root == '':
            if root.startswith("~/"):
                release_root = os.path.expanduser(root)
            else:
                release_root = os.path.abspath(root)
        if not os.path.exists(release_root):
            try:
                print("Creating release root %s" % release_root)
                os.makedirs(release_root)
            except Exception as e:
                sys.exit("Error while creating %s: %s" % (release_root, e))
        release_version = get_release_version()
    else:
        conf = load_rc()
        release_root = conf['root']
        if 'release_version' in conf:
            release_version = conf['release_version']
        else:
            release_version = get_release_version()
    store_rc(release_root, release_version)

    check_prerequisites()

    try:
        load_release(release_root, release_version)
    except Exception as e:
        sys.exit("Failed initializing. %s" % e)

    state.save()

    main_menu = ConsoleMenu(title="Solr Operator ReleaseWizard",
                            subtitle=get_releasing_text,
                            prologue_text="Welcome to the release wizard. From here you can manage the process including creating new RCs. "
                                          "All changes are persisted, so you can exit any time and continue later. Make sure to read the Help section.",
                            epilogue_text="® 2020 The Solr Operator project. Licensed under the Apache License 2.0\nScript version %s)" % getScriptVersion(),
                            clear_screen=False)

    todo_menu = ConsoleMenu(title=get_releasing_text,
                            subtitle=get_subtitle,
                            prologue_text=None,
                            epilogue_text=None,
                            clear_screen=False)
    todo_menu.exit_item = CustomExitItem("Return")

    for todo_group in state.todo_groups:
        if todo_group.num_applies() >= 0:
            menu_item = todo_group.get_menu_item()
            menu_item.set_menu(todo_menu)
            todo_menu.append_item(menu_item)

    main_menu.append_item(SubmenuItem(get_todo_menuitem_title, todo_menu, menu=main_menu))
    main_menu.append_item(FunctionItem(get_start_new_rc_menu_title, start_new_rc))
    main_menu.append_item(FunctionItem('Clear and restart current RC', state.clear_rc))
    main_menu.append_item(FunctionItem("Clear all state, restart the %s release" % state.release_version, reset_state))
    main_menu.append_item(FunctionItem('Start release for a different version', release_other_version))
    main_menu.append_item(FunctionItem('Generate Asciidoc guide for this release', generate_asciidoc))
    # main_menu.append_item(FunctionItem('Dump YAML', dump_yaml))
    main_menu.append_item(FunctionItem('Help', help))

    main_menu.show()


sys.path.append(os.path.dirname(__file__))
current_git_root = os.path.abspath(
    os.path.join(os.path.abspath(os.path.dirname(__file__)), os.path.pardir, os.path.pardir))

dry_run = False

# Agent mode: set when the wizard is driven through subcommands instead of the menus
agent_mode = False
agent_yes = False
agent_inputs = {}


class AgentStop(Exception):
    exit_code = 1
    heading = "Error"

    def __init__(self, message, items=None):
        super().__init__(message)
        self.message = message
        self.items = items or []


class Blocked(AgentStop):
    exit_code = 3
    heading = "Blocked"


class NeedsInput(AgentStop):
    exit_code = 4
    heading = "Needs input"


class NeedsConfirmation(AgentStop):
    exit_code = 5
    heading = "Needs confirmation"


class Failed(AgentStop):
    exit_code = 6
    heading = "Failed"


def ask_input(name, prompt):
    if agent_mode:
        if name in agent_inputs:
            return agent_inputs[name]
        raise NeedsInput("Ask the release manager, then re-run with `--input %s=<value>`." % name,
                         ["`%s`: %s" % (name, prompt)])
    return str(input("%s " % prompt))

major_minor = ['major', 'minor']
script_path = os.path.dirname(os.path.realpath(__file__))


def checkout_root():
    """The checkout the wizard was started in, which the release is made from"""
    return subprocess.run("git rev-parse --show-toplevel", shell=True, capture_output=True, text=True).stdout.strip()


def check_checkout():
    top = checkout_root()
    if not top or not os.path.exists(os.path.join(top, 'version', 'version.go')):
        # On stdout, which may be piped into an agent
        print("Start the release wizard from the root of a Solr Operator checkout, on the branch of the release.")
        sys.exit(1)


def wizard_command():
    """The wizard as it was invoked, with the interpreter if it is not the one the script would pick itself"""
    default_python = shutil.which('python3')
    if default_python and os.path.realpath(default_python) == os.path.realpath(sys.executable):
        return sys.argv[0]
    return "%s %s" % (sys.executable, sys.argv[0])


def git_checkout_folder():
    return state.get_git_checkout_folder()


def tail_file(file, lines):
    bufsize = 8192
    fsize = os.stat(file).st_size
    with open(file) as f:
        if bufsize >= fsize:
            bufsize = fsize
        idx = 0
        while True:
            idx += 1
            seek_pos = fsize - bufsize * idx
            if seek_pos < 0:
                seek_pos = 0
            f.seek(seek_pos)
            data = []
            data.extend(f.readlines())
            if len(data) >= lines or f.tell() == 0 or seek_pos == 0:
                if not seek_pos == 0:
                    print("Tailing last %d lines of file %s" % (lines, file))
                print(''.join(data[-lines:]))
                break


def run_with_log_tail(command, cwd, logfile=None, tail_lines=10, tee=False, live=False, shell=None, env=None):
    fh = sys.stdout
    if logfile:
        logdir = os.path.dirname(logfile)
        if not os.path.exists(logdir):
            os.makedirs(logdir)
        fh = open(logfile, 'w')
    if agent_mode:
        print("```")
    rc = run_follow(command, cwd, fh=fh, tee=tee, live=live, shell=shell, env=env)
    if logfile:
        fh.close()
        if not tee and tail_lines and tail_lines > 0:
            tail_file(logfile, tail_lines)
    if agent_mode:
        print("```")
    return rc


def ask_yes_no(text):
    if agent_mode:
        if agent_yes:
            return True
        raise NeedsConfirmation("The wizard asks: %s\n\nAsk the release manager, and re-run with `--yes` if they agree." % text)
    answer = None
    while answer not in ['y', 'n']:
        answer = str(input("\nQ: %s (y/n): " % text))
    print("\n")
    return answer == 'y'


def abbreviate_line(line, width):
    line = line.rstrip()
    if len(line) > width:
        line = "%s.....%s" % (line[:(width / 2 - 5)], line[-(width / 2):])
    else:
        line = "%s%s" % (line, " " * (width - len(line) + 2))
    return line


def print_line_cr(line, linenum, stdout=True, tee=False):
    if agent_mode:
        return
    if not tee:
        if not stdout:
            print("[line %s] %s" % (linenum, abbreviate_line(line, 80)), end='\r')
    else:
        if line.endswith("\r"):
            print(line.rstrip(), end='\r')
        else:
            print(line.rstrip())


def run_follow(command, cwd=None, fh=sys.stdout, tee=False, live=False, shell=None, env=None):
    doShell = '&&' in command or '&' in command or shell is not None
    if not doShell and not isinstance(command, list):
        command = shlex.split(command)
    process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd,
                               universal_newlines=True, bufsize=0, close_fds=True, shell=doShell, env=env)
    lines_written = 0

    fl = fcntl.fcntl(process.stdout, fcntl.F_GETFL)
    fcntl.fcntl(process.stdout, fcntl.F_SETFL, fl | os.O_NONBLOCK)

    flerr = fcntl.fcntl(process.stderr, fcntl.F_GETFL)
    fcntl.fcntl(process.stderr, fcntl.F_SETFL, flerr | os.O_NONBLOCK)

    endstdout = endstderr = False
    errlines = []
    while not (endstderr and endstdout):
        lines_before = lines_written
        if not endstdout:
            try:
                if live:
                    chars = process.stdout.read()
                    if chars == '' and process.poll() is not None:
                        endstdout = True
                    else:
                        fh.write(chars)
                        fh.flush()
                        if '\n' in chars:
                            lines_written += 1
                else:
                    line = process.stdout.readline()
                    if line == '' and process.poll() is not None:
                        endstdout = True
                    else:
                        fh.write("%s\n" % line.rstrip())
                        fh.flush()
                        lines_written += 1
                        print_line_cr(line, lines_written, stdout=(fh == sys.stdout), tee=tee)

            except Exception as ioe:
                pass
        if not endstderr:
            try:
                if live:
                    chars = process.stderr.read()
                    if chars == '' and process.poll() is not None:
                        endstderr = True
                    else:
                        fh.write(chars)
                        fh.flush()
                        if '\n' in chars:
                            lines_written += 1
                else:
                    line = process.stderr.readline()
                    if line == '' and process.poll() is not None:
                        endstderr = True
                    else:
                        errlines.append("%s\n" % line.rstrip())
                        lines_written += 1
                        print_line_cr(line, lines_written, stdout=(fh == sys.stdout), tee=tee)
            except Exception as e:
                pass

        if not lines_written > lines_before:
            # if no output then sleep a bit before checking again
            time.sleep(0.1)

    if not agent_mode:
        print(" " * 80)
    rc = process.poll()
    if len(errlines) > 0:
        for line in errlines:
            fh.write("%s\n" % line.rstrip())
            fh.flush()
    return rc


def is_windows():
    return platform.system().startswith("Win")

def is_mac():
    return platform.system().startswith("Darwin")

def is_linux():
    return platform.system().startswith("Linux")

class Commands(SecretYamlObject):
    yaml_tag = u'!Commands'
    hidden_fields = ['todo_id']
    cmd_continuation_char = "^" if is_windows() else "\\"
    def __init__(self, root_folder, commands_text=None, commands=None, logs_prefix=None, run_text=None, enable_execute=None,
                 confirm_each_command=None, env=None, vars=None, todo_id=None, remove_files=None):
        self.root_folder = root_folder
        self.commands_text = commands_text
        self.vars = vars
        self.env = env
        self.run_text = run_text
        self.remove_files = remove_files
        self.todo_id = todo_id
        self.logs_prefix = logs_prefix
        self.enable_execute = enable_execute
        self.confirm_each_command = confirm_each_command
        self.commands = commands
        for c in self.commands:
            c.todo_id = todo_id

    @classmethod
    def from_yaml(cls, loader, node):
        fields = loader.construct_mapping(node, deep = True)
        return Commands(**fields)

    def run(self, start=1, end=None):
        root = self.get_root_folder()
        self.failed_index = None

        if self.commands_text:
            print(self.get_commands_text())
        if agent_mode:
            print("```sh")
        if self.env:
            for key in self.env:
                val = self.jinjaify(self.env[key])
                os.environ[key] = val
                if is_windows():
                    print("\n  SET %s=%s" % (key, val))
                else:
                    print("\n  export %s=%s" % (key, val))
        print(abbreviate_homedir("\n  cd %s" % root))
        commands = ensure_list(self.commands)
        for cmd in commands:
            for line in cmd.display_cmd():
                print("  %s" % line)
        if agent_mode:
            print("```")
        print()
        if not self.enable_execute is False:
            if self.run_text:
                print("\n%s\n" % self.get_run_text())
            if len(commands) > 1 and not agent_mode:
                if not self.confirm_each_command is False:
                    print("You will get prompted before running each individual command.")
                else:
                    print(
                        "You will not be prompted for each command but will see the output of each. If one command fails the execution will stop.")
            success = True
            if agent_mode or ask_yes_no("Do you want me to run these commands now?"):
                if self.remove_files and start == 1:
                    for _f in ensure_list(self.get_remove_files()):
                        f = os.path.join(root, _f)
                        if os.path.exists(f):
                            filefolder = "File" if os.path.isfile(f) else "Folder"
                            if ask_yes_no("%s %s already exists. Shall I remove it now?" % (filefolder, f)) and not dry_run:
                                if os.path.isdir(f):
                                    shutil.rmtree(f)
                                else:
                                    os.remove(f)
                index = 0
                log_folder = self.logs_prefix if len(commands) > 1 else None
                for cmd in commands:
                    index += 1
                    if index < start and not cmd.always:
                        continue
                    if end and index > end:
                        break
                    if len(commands) > 1:
                        log_prefix = "%02d_" % index
                    else:
                        log_prefix = self.logs_prefix if self.logs_prefix else ''
                    if not log_prefix[-1:] == '_':
                        log_prefix += "_"
                    cwd = root
                    if cmd.cwd:
                        cwd = os.path.join(root, cmd.cwd)
                    folder_prefix = ''
                    if cmd.cwd:
                        folder_prefix = cmd.cwd + "_"
                    if agent_mode or self.confirm_each_command is False or len(commands) == 1 or ask_yes_no("Shall I run '%s' in folder '%s'" % (cmd, cwd)):
                        if self.confirm_each_command is False or agent_mode:
                            print("------------\nRunning '%s' in folder '%s'" % (cmd, cwd))
                        logfilename = cmd.logfile
                        logfile = None
                        # Quoted whole, or a dry run would still run whatever follows a && or ;
                        cmd_to_run = ("echo %s" % shlex.quote("Dry run, command is: %s" % cmd.get_cmd())) if dry_run \
                            else cmd.get_cmd()
                        if cmd.redirect:
                            try:
                                out = run(cmd_to_run, cwd=cwd)
                                mode = 'a' if cmd.redirect_append is True else 'w'
                                with open(os.path.join(root, cwd, cmd.get_redirect()), mode) as outfile:
                                    outfile.write(out)
                                    outfile.flush()
                                print("Wrote %s bytes to redirect file %s" % (len(out), cmd.get_redirect()))
                            except Exception as e:
                                print("Command %s failed: %s" % (cmd_to_run, e))
                                success = False
                                break
                        else:
                            if not cmd.stdout:
                                if not log_folder:
                                    log_folder = os.path.join(state.get_rc_folder(), "logs")
                                elif not os.path.isabs(log_folder):
                                    log_folder = os.path.join(state.get_rc_folder(), "logs", log_folder)
                                if not logfilename:
                                    logfilename = "%s.log" % re.sub(r"\W", "_", cmd.get_cmd())
                                logfile = os.path.join(log_folder, "%s%s%s" % (log_prefix, folder_prefix, logfilename))
                                if cmd.tee and not agent_mode:
                                    print("Output of command will be printed (logfile=%s)" % logfile)
                                elif cmd.live:
                                    print("Output will be shown live byte by byte")
                                    logfile = None
                                else:
                                    print("Wait until command completes... Full log in %s\n" % logfile)
                                if cmd.comment:
                                    print("# %s\n" % cmd.get_comment())
                            start_time = time.time()
                            additional_env = None
                            user_env = cmd.get_env()
                            if user_env is not None:
                                additional_env = os.environ.copy()
                                for k in user_env:
                                    additional_env[k] = user_env[k]
                            returncode = run_with_log_tail(cmd_to_run, cwd, logfile=logfile, tee=cmd.tee and not agent_mode, tail_lines=25,
                                                           live=cmd.live, shell=cmd.shell, env=additional_env)
                            elapsed = time.time() - start_time
                            if not returncode == 0:
                                if cmd.should_fail:
                                    print("Command failed, which was expected")
                                    success = True
                                else:
                                    print("WARN: Command %s returned with error" % cmd.get_cmd())
                                    success = False
                                    break
                            else:
                                if cmd.should_fail and not dry_run:
                                    print("Expected command to fail, but it succeeded.")
                                    success = False
                                    break
                                else:
                                    if elapsed > 30:
                                        print("Command completed in %s seconds" % elapsed)
            if not success:
                self.failed_index = index
                print("WARNING: One or more commands failed, you may want to check the logs")
            return success

    def get_root_folder(self):
        return self.jinjaify(self.root_folder)

    def get_commands_text(self):
        return self.jinjaify(self.commands_text)

    def get_run_text(self):
        return self.jinjaify(self.run_text)

    def get_remove_files(self):
        return self.jinjaify(self.remove_files)

    def get_vars(self):
        myvars = {}
        if self.vars:
            for k in self.vars:
                val = self.vars[k]
                if callable(val):
                    myvars[k] = expand_jinja(val(), vars=myvars)
                else:
                    myvars[k] = expand_jinja(val, vars=myvars)
        return myvars

    def jinjaify(self, data, join=False):
        if not data:
            return None
        v = self.get_vars()
        if self.todo_id:
            v.update(state.get_todo_by_id(self.todo_id).get_vars())
        if isinstance(data, list):
            if join:
                return expand_jinja(" ".join(data), v)
            else:
                res = []
                for rf in data:
                    res.append(expand_jinja(rf, v))
                return res
        else:
            return expand_jinja(data, v)


def abbreviate_homedir(line):
    if is_windows():
        if 'HOME' in os.environ:
            return re.sub(r'([^/]|\b)%s' % os.path.expanduser('~'), "\\1%HOME%", line)
        elif 'USERPROFILE' in os.environ:
            return re.sub(r'([^/]|\b)%s' % os.path.expanduser('~'), "\\1%USERPROFILE%", line)
    else:
        return re.sub(r'([^/]|\b)%s' % os.path.expanduser('~'), "\\1$HOME", line)


class Command(SecretYamlObject):
    yaml_tag = u'!Command'
    hidden_fields = ['todo_id']
    def __init__(self, cmd, cwd=None, stdout=None, logfile=None, tee=None, live=None, comment=None, vars=None,
                 todo_id=None, should_fail=None, redirect=None, redirect_append=None, shell=None, env=None,
                 always=None):
        self.cmd = cmd
        # Runs even when resuming with --from past it, such as unlocking the GPG key
        self.always = always
        self.cwd = cwd
        self.comment = comment
        self.logfile = logfile
        self.vars = vars
        self.env = env
        self.tee = tee
        self.live = live
        self.stdout = stdout
        self.should_fail = should_fail
        self.shell = shell
        self.todo_id = todo_id
        self.redirect_append = redirect_append
        self.redirect = redirect
        if tee and stdout:
            self.stdout = None
            print("Command %s specifies 'tee' and 'stdout', using only 'tee'" % self.cmd)
        if live and stdout:
            self.stdout = None
            print("Command %s specifies 'live' and 'stdout', using only 'live'" % self.cmd)
        if live and tee:
            self.tee = None
            print("Command %s specifies 'tee' and 'live', using only 'live'" % self.cmd)
        if redirect and (tee or stdout or live):
            self.tee = self.stdout = self.live = None
            print("Command %s specifies 'redirect' and other out options at the same time. Using redirect only" % self.cmd)

    @classmethod
    def from_yaml(cls, loader, node):
        fields = loader.construct_mapping(node, deep = True)
        return Command(**fields)

    def get_comment(self):
        return self.jinjaify(self.comment)

    def get_redirect(self):
        return self.jinjaify(self.redirect)

    def get_cmd(self):
        return self.jinjaify(self.cmd, join=True)

    def get_vars(self):
        myvars = {}
        if self.vars:
            for k in self.vars:
                val = self.vars[k]
                if callable(val):
                    myvars[k] = expand_jinja(val(), vars=myvars)
                else:
                    myvars[k] = expand_jinja(val, vars=myvars)
        return myvars

    def get_env(self):
        return self.jinjaify(self.env) if self.env is not None else None

    def __str__(self):
        return self.get_cmd()

    def jinjaify(self, data, join=False):
        v = self.get_vars()
        if self.todo_id:
            v.update(state.get_todo_by_id(self.todo_id).get_vars())
        if isinstance(data, list):
            if join:
                return expand_jinja(" ".join(data), v)
            else:
                res = []
                for rf in data:
                    res.append(expand_jinja(rf, v))
                return res
        if isinstance(data, dict):
            res = {}
            for k in data:
                val = data[k]
                if callable(val):
                    res[k] = expand_jinja(val(), vars=v)
                else:
                    res[k] = expand_jinja(val, vars=v)
            return res
        else:
            return expand_jinja(data, v)

    def display_cmd(self):
        lines = []
        pre = post = ''
        if self.comment:
            if is_windows():
                lines.append("REM %s" % self.get_comment())
            else:
                lines.append("# %s" % self.get_comment())
        if self.cwd:
            lines.append("pushd %s" % self.cwd)
        env = self.get_env()
        if env is not None:
            for k in env:
                lines.append("%s=%s \\" % (k, env[k]))
        redir = "" if self.redirect is None else " %s %s" % (">" if self.redirect_append is None else ">>" , self.get_redirect())
        line = "%s%s" % (expand_multiline(self.get_cmd(), indent=2), redir)
        # Print ~ or %HOME% rather than the full expanded homedir path
        line = abbreviate_homedir(line)
        lines.append(line)
        if self.cwd:
            lines.append("popd")
        return lines

class UserInput(SecretYamlObject):
    yaml_tag = u'!UserInput'

    def __init__(self, name, prompt, type=None):
        self.type = type
        self.prompt = prompt
        self.name = name

    @classmethod
    def from_yaml(cls, loader, node):
        fields = loader.construct_mapping(node, deep = True)
        return UserInput(**fields)

    def run(self, dict=None):
        correct = False
        while not correct:
            try:
                result = ask_input(self.name, "%s :" % self.prompt)
                if self.type and self.type == 'int':
                    result = int(result)
                correct = True
            except AgentStop:
                raise
            except Exception as e:
                if agent_mode:
                    raise NeedsInput("Incorrect input for `%s`: %s" % (self.name, e), ["`%s`: %s" % (self.name, self.prompt)])
                print("Incorrect input: %s, try again" % e)
                continue
            if dict:
                dict[self.name] = result
            return result


def create_ical(todo):
    if agent_mode or ask_yes_no("Do you want to add a Calendar reminder for the close vote time?"):
        c = Calendar()
        e = Event()
        e.name = "Solr Operator %s vote ends" % state.release_version
        e.begin = vote_close_72h_date()
        e.description = "Remember to sum up votes and continue release :)"
        c.events.add(e)
        ics_file = os.path.join(state.get_rc_folder(), 'vote_end.ics')
        with open(ics_file, 'w') as my_file:
            my_file.writelines(c)
        open_file(ics_file)
    return True


today = datetime.now(timezone.utc).date()
sundays = {(today + timedelta(days=x)): 'Sunday' for x in range(10) if (today + timedelta(days=x)).weekday() == 6}
y = datetime.now(timezone.utc).year
years = [y, y+1]
non_working = holidays.CA(years=years) + holidays.US(years=years) + holidays.UK(years=years) \
              + holidays.DE(years=years) + holidays.NO(years=years) + holidays.IND(years=years) + holidays.RU(years=years)


def vote_close_72h_date():
    # Voting open at least 72 hours according to ASF policy
    return datetime.now(timezone.utc) + timedelta(hours=73)


def vote_close_72h_holidays():
    days = 0
    day_offset = -1
    holidays = []
    # Warn RM about major holidays coming up that should perhaps extend the voting deadline
    # Warning will be given for Sunday or a public holiday observed by 3 or more [CA, US, EN, DE, NO, IND, RU]
    while days < 3:
        day_offset += 1
        d = today + timedelta(days=day_offset)
        if not (d in sundays or (d in non_working and len(non_working[d]) >= 2)):
            days += 1
        else:
            if d in sundays:
                holidays.append("%s (Sunday)" % d)
            else:
                holidays.append("%s (%s)" % (d, non_working[d]))
    return holidays if len(holidays) > 0 else None


def prepare_announce(todo):
    if not os.path.exists(state.get_solr_operator_news_file()):
        solr_operator_text = expand_jinja("(( template=announce_solr_operator ))")
        with open(state.get_solr_operator_news_file(), 'w') as fp:
            fp.write(solr_operator_text)
        # print("Wrote Solr Operator announce draft to %s" % solr_operator_news_file)
    else:
        print("Draft already exist, not re-generating")
    return True

def git_output(args, cwd):
    """Run a git command quietly, returning its stripped stdout, or None if it failed."""
    if not os.path.isdir(cwd):
        return None
    result = subprocess.run(['git'] + args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if result.returncode != 0:
        return None
    return result.stdout.strip()


def push_rc_branch(todo):
    folder = state.get_git_checkout_folder()
    rc_branch = state.get_rc_branch()
    git_rev = state.get_todo_state_by_id('build_rc').get('git_rev') if state.ensure_rc_commit() else None
    if not git_rev:
        print("The release commit for RC%d is not known, so there is nothing to push" % state.rc_number)
        return False

    remote_heads = git_output(['ls-remote', '--heads', 'origin', 'refs/heads/%s' % rc_branch], folder)
    if remote_heads is None:
        print("Could not check whether %s exists on origin" % rc_branch)
        return False
    remote_rev = remote_heads.split()[0] if remote_heads else None

    cmd = ['push', 'origin', '%s:refs/heads/%s' % (git_rev, rc_branch)]
    if remote_rev == git_rev:
        print("%s is already at the release commit %s, there is nothing to push." % (rc_branch, git_rev))
        print("To rebuild the RC Docker image from it, re-run the GitHub Actions workflow run for %s.\n" % rc_branch)
        return True
    elif remote_rev:
        print("%s already exists on origin, at %s rather than the release commit %s." % (rc_branch, remote_rev, git_rev))
        if state.get_todo_by_id('initiate_vote').is_done():
            print("The vote for RC%d has already started, so its RC branch must not change. Start a new RC instead." % state.rc_number)
            return False
        if not ask_yes_no("Overwrite %s with %s? This also overwrites the RC Docker image" % (rc_branch, git_rev)):
            return False
        # Only overwrite what we just looked at, in case someone else pushed in the meantime
        cmd = ['push', '--force-with-lease=refs/heads/%s:%s' % (rc_branch, remote_rev)] + cmd[1:]

    print("Running: git %s" % " ".join(cmd))
    if dry_run:
        print("Dry run, not pushing")
        return True
    result = subprocess.run(['git'] + cmd, cwd=folder)
    if result.returncode != 0:
        print("Pushing %s failed" % rc_branch)
        return False
    print()
    return True


def delete_rc_branches(todo):
    rc_branches = state.get_remote_rc_branches()
    if rc_branches is None:
        return False
    if not rc_branches:
        print("There are no RC branches left for %s on origin, there is nothing to delete.\n" % state.release_version)
        return True
    print("These RC branches of %s are on origin:\n" % state.release_version)
    for n in sorted(rc_branches):
        print("  rc/%s-rc%d  (%s), RC Docker image %s" % (state.release_version, n, rc_branches[n], get_rc_docker_image(n)))
    print()
    if not ask_yes_no("Delete these RC branches, and so their RC Docker images?"):
        return False
    # One branch per push: GitHub does not create events for pushes that delete more than three refs at once,
    # and the RC Docker images are deleted by the workflow that each branch deletion event triggers.
    deleted_all = True
    for n in sorted(rc_branches):
        deleted_all = delete_remote_rc_branch(n) and deleted_all
    print()
    return deleted_all


def check_artifacts_available(todo):
    try:
        cdnUrl = expand_jinja("https://dlcdn.apache.org/solr/solr-operator/{{ release_version }}/solr-operator-{{ release_version }}.tgz.asc")
        load(cdnUrl)
        print("Found %s" % cdnUrl)
    except Exception as e:
        print("Could not fetch %s (%s)" % (cdnUrl, e))
        return False

    return True

def load_lines(file, from_line=0):
    if os.path.exists(file):
        with open(file, 'r') as fp:
            return fp.readlines()[from_line:]
    else:
        return ["<Please paste the announcement text here>\n"]


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        print('Keyboard interrupt...exiting')
