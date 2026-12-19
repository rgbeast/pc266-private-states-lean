# Scope of the novelty claim

Literature and code review, 19 December 2026. The bibliography in [the manuscript](paper/paper.pdf) gives the references used in the proofs. This note records what the search supports and where the claim stops.

## Assessment

The defensible contribution is a Lean 4 proof connecting three operational rate predicates on the PC-266 residual inputs and transferring the one-bit key bound to two specified limit operations. The formal steps include a protocol transformation uniform over finite purifications, a finite realization of a countably branching stage total on **all** matrices, and the passage from stabilized instrument convergence to private-state tests. The two top-level statements are [three_rates and operational_bound](lean/Main.lean). The fraction and unbounded-gap statements are [operational_fraction and operational_gap](lean/stages/Transfer.lean).

I found no public proof assistant development in the sources searched that checks this entire chain. This is a scoped search result. It leaves open earlier formalizations under different names, unindexed repositories and concurrent work. The manuscript makes no priority claim for a physical bound, an abstract LOCC theorem, or a first formal definition of LOCC.

## Comparison by claim

| Claim | Closest antecedent | What to credit or qualify |
|---|---|---|
| One-bit lockability | [Horodecki et al.](https://doi.org/10.1103/PhysRevLett.94.200501) on locking by loss of a qubit and [Liu, Yu and Qiao, Theorem 1](https://arxiv.org/abs/2612.26590v1) on simultaneous loss of key and entanglement | The code family, scaling and converse bound come from the latter construction. This paper concerns key only. |
| Classical key and private states | [Horodecki et al., IX.C, Theorem 5](https://arxiv.org/pdf/quant-ph/0506189v2#page=22) and [Wilde, Tomamichel and Berta, ``2.4 and 4.2](https://arxiv.org/pdf/1602.08898) | Known equivalence and privacy test. Our reverse direction starts from amplitudes with local memories. It constructs an explicit padded protocol, then proves independence of the reduction by polarization. The rate theorem is specialized to the indicated sources. |
| Constants | [Fuchs and van de Graaf](https://arxiv.org/abs/quant-ph/9712042), [Powers and Størmer](https://doi.org/10.1007/BF01645492) | The full-norm bound is 2√t. The scalar example in [Equivalence.lean](lean/Equivalence.lean) tests a proposed inference from (13) and (127) in the cited preprint. It leaves the stronger bound (123) undecided. |
| Positive reweighting | [Bayer and Teichmann, Corollary 2](https://arxiv.org/pdf/math/0502473v2) | Positive cubature already gives the relevant existence result for integrable features. Our proof uses a basis and a residual correction, followed by support reduction. One extra coordinate forces nonempty support. |
| Bounded branching | [Chitambar et al., Theorem 2 and Appendix A](https://arxiv.org/pdf/1210.4583v2), [Cohen, Theorem 3](https://arxiv.org/pdf/1904.10980), [Leung, Winter and Yu, Theorems 4 and 8](https://arxiv.org/pdf/1904.10985) | Prior work preserves finite final labels and depth, bounds local outcomes by squared channel Kraus rank in Cohen's model, or decomposes protocols into mixtures of protocols of bounded width. This formalization preserves the total channel, allows extra rounds and uses explicit local Kraus data. |
| Limits of instruments | [Chitambar et al., ``2.1–2.2](https://arxiv.org/pdf/1210.4583v2#page=4) and [Liu's suggestion](https://github.com/OpenRSI-Foundation/physics-commons/issues/923#issuecomment-7848243848) | Full key and shield are fixed before approximation. The proof uses the specified state test and labelled links. It does not establish a general correspondence with abstract LOCC, a separately defined diamond norm, or secrecy of an infinite transcript. |

## PC-266 and prior work by this author

The [problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-266) and the Commons contribution list were checked for overlapping submissions.

- [Titov, #133](https://github.com/OpenRSI-Foundation/physics-commons/issues/133) studies reverse-hashing saturation. [Rubtsov, #923](https://github.com/OpenRSI-Foundation/physics-commons/issues/923) treats a conditional sector bound. Neither supplies a premise for this proof.
- [Zhang and Cui, #2360](https://github.com/OpenRSI-Foundation/physics-commons/issues/2360) reduce the shields. Their [#3251](https://github.com/OpenRSI-Foundation/physics-commons/issues/3251) achieves every fixed fraction below one half for both rates. Our fraction below one third should not be presented as a record.
- [Rubtsov, #2634](https://github.com/OpenRSI-Foundation/physics-commons/issues/2634) verifies the earlier discrete stopping model. Its five Lean modules are included verbatim in [lean/base](lean/base) at [revision 2dc40a0](https://github.com/rgbeast/pc266-lockability-lean/tree/2dc40a0eeaaaa740731f917d4094b74657260084). The present proof reuses in particular the finite decoder, rank estimate and collective converse. It supplies a separate route through private outputs. No strict inclusion between the stopping and limit models is claimed.

## Search coverage

The search covered arXiv papers and references on private states, secret key, privacy tests, finite-width LOCC, instruments, closure and cubature. It also covered Physics Commons and public Lean code, sampling GitHub searches for `LOCC`, `privateState`, `pdit`, `distillableKey` and `secretKeyRate` with a Lean language filter. Relevant infrastructure includes [Lean-Quantum](https://arxiv.org/abs/2607.05492), [Lean-QIT](https://arxiv.org/abs/2607.09632) and the [one-way LOCC source](https://github.com/QuAIR/Lean-QIT/blob/8a931d4bda61ba503cfc0728704cfef5dedf2cff/QIT/Protocols/LOCC.lean). These libraries are related work. The development builds on mathlib and the five included source files.

The [editor's invitation](https://github.com/OpenRSI-Foundation/physics-commons/issues/923#issuecomment-7876105247) concerns submission as a separate contribution. It does not establish novelty or constitute review of this manuscript.
