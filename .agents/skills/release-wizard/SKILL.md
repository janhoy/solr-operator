---
name: release-wizard
description: Drive the Solr Operator release wizard on behalf of a release manager - start or resume a release, run its checklist steps, and stop for the human at every outward-facing step.
when_to_use: The user asks to make, continue, or check on a Solr Operator release or release candidate, or mentions the release wizard.
---

# Release wizard

Run `./hack/release/wizard/releaseWizard.py agentic` from the repository root and follow the guide
it prints. It ends with the current release status and tells you whether to resume a release or ask
for a new version.
