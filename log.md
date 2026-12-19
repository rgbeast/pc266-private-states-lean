# Work log for PC-266

19 December 2026, UTC. Grigory I. Rubtsov with OpenAI Codex. This is a condensed record of research and verification. The source repository excludes private conversations.

- **20:15–20:26**. Rebuilt the five modules used from the previous paper. Formalized private-state readout, public transcript blocks, output closure, the flagged decoder and residual converse. Checked 52 local theorems.
- **20:52–21:06**. Proved the square-root estimate, block alignment, coherent lift, local implementation and purification independence. Compared the trace-distance conventions with Theorem 5 of Horodecki et al. Checked 105 local theorems.
- **21:24–21:37**. Compared finite local trees and links with the definitions of Chitambar et al. Proved convergence of totals, finite approximation and the corresponding rate bounds. Checked 153 local theorems.
- **22:38–22:42**. Audited the assumptions on instrument records and finite branching. A signed record with identity total showed why branch positivity required explicit treatment. Added finite positive reweighting.
- **22:56–23:10**. Proved complete positivity and trace preservation from countable Kraus data. Compressed local nodes, joined finite histories, proved the induction at finite depth and transferred the limits to the operational families. Checked the labelled records and an infinite geometric outcome example. The 14 stage modules contributed 67 theorem reports.
- **23:30 onward**. Reviewed the PC-266 contributions, primary papers and related Lean projects. Created this separate repository, verified the original five sources against revision 2dc40a0 and collected the main claims in `Main.lean`. Prepared the manuscript and [novelty review](NOVELTY.md). Repeated the PDF build and checked reference coverage.
- **Local verification**. Started with an empty object directory and preinstalled mathlib. The shell sessions were interrupted at `TreeChannel.lean`, `stages/Assemble.lean` and during the final audit. Resumed from the completed objects in the same directory and restarted the combined axiom audit. All 49 project modules were compiled from the sources distributed here.
  The 226 axiom queries ran in eight batches with the same imports. Every report matched its expected name in order, with no duplicates. The dependency allowlist passed.
