# Reviewer messages

## Lean reader

I've written a two-page map of the uniqueness argument in `openai/NavierStokesAndEuler` at `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, and I'd like one careful outside read. It is a statement-and-consumer reading: I read what each theorem states and how the next step consumes it, not the proof terms. Nothing was recompiled, and I am not claiming a defect. I used an AI assistant to help draft and check the maps, so row-level errors are what I most want caught.

Version read: `ns-audit-public` at `92cbc06d`.

About 20 minutes for the front door, plus whichever rows you test. The checkpoints are in proof order; checkpoint 3 has its own seven-stage companion map with a declaration named at every stage, so it is the easiest row to test against the source if you want a starting point.

- Front door (Markdown): https://github.com/mrfentmen/ns-audit-public/blob/92cbc06d/UNIQUENESS_PROOF_MAP_SHORT.md
- Front door (PDF, 2 pages): https://github.com/mrfentmen/ns-audit-public/blob/92cbc06d/UNIQUENESS_PROOF_MAP_SHORT.pdf
- The chain behind checkpoint 3: https://github.com/mrfentmen/ns-audit-public/blob/92cbc06d/PRESSURE_RECOVERY_MAP.md

Two asks: (1) mark the first sentence where you stop following, and (2) pick any three table rows and check each against the source at that commit. Reply to this message or open an issue on the public repo; I'll credit corrections and apply them. I'm unaffiliated with OpenAI.

## PDE reader

I've written a two-page map of the uniqueness argument in `openai/NavierStokesAndEuler` at `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, and I'd like one careful outside read from someone who knows the energy method. It is a statement-and-consumer reading: I read what each theorem states and how the next step consumes it, not the proof terms. Nothing was recompiled, and I am not claiming a defect. I used an AI assistant to help draft and check the map, so any step that reads wrong mathematically is what I most want caught.

Version read: `ns-audit-public` at `92cbc06d`.

About 20 minutes: https://github.com/mrfentmen/ns-audit-public/blob/92cbc06d/UNIQUENESS_PROOF_MAP_SHORT.pdf

Two asks: (1) mark the first sentence where you stop following, and (2) tell me whether the pressure treatment reads correctly to you: recovered from the equation, with no decay or normalization assumption on the pressure. Reply to this message, or open an issue on the public repo; I'll credit corrections and apply them. I'm unaffiliated with OpenAI.
