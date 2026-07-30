# KLSposet

Lean formalization of the combinatorial parts of http://arxiv.org/abs/2607.26305.

Under Instruction 0002, the active target is the manuscript's combinatorial
theory of the finite sets `Z_ss`; statements specifically about
Emerton--Gee stacks and crystalline-locus geometry are out of scope. The final
simplicity proof uses the supplied combinatorial zero-coordinate invariant
in place of the manuscript's stack-dimension argument.

## Build

From this directory, run:

```text
lake build
```

The controller owns the Lean toolchain and Lake dependency files; the project
uses the controller-provided precompiled mathlib cache.

## Manuscript map

- `KLSposet.Basic` records the standing odd base and residue
  degree, the notation `q = p ^ f`, and the cyclic index type `ZMod f` through
  `KLSposet.StandingParameters`,
  `KLSposet.StandingParameters.residueCardinality`, and
  `KLSposet.CyclicIndex`.
- `KLSposet.Hodge` formalizes `def:hodge-type` and
  `def:operators`. Its principal declarations are
  `KLSposet.HodgeType`,
  `KLSposet.HodgeType.IsPBounded`, and the verified operations
  `KLSposet.PBoundedHodgeType.mu`,
  `KLSposet.PBoundedHodgeType.theta`, and
  `KLSposet.PBoundedHodgeType.nu`.
- `KLSposet.PhantomWeight` implements the weighted translation
  exponent and lattice, the translation action on bounded Hodge types, the
  phantom-weight coordinate structure and encoding, its invariance under the
  translation lattice, and the three displayed phantom-weight operations with
  verified coordinate bounds and both local `mu`/`nu` inverse identities. It
  now includes the translation setoid and quotient, a canonical representative,
  the equivalence `KLSposet.PhantomWeight.translationClassEquivPhantom`,
  validity correspondence for all three Hodge operations, and the generated
  phantom-weight equivalence relation. The Hodge-level theorems
  `KLSposet.PhantomWeight.hodge_nu_mu_translationEquivalent` and
  `KLSposet.PhantomWeight.hodge_mu_nu_translationEquivalent`
  prove that the two displayed invertible composites lie in the original
  translation class. The theorems
  `KLSposet.PhantomWeight.ofHodge_mu`,
  `KLSposet.PhantomWeight.ofHodge_theta`, and
  `KLSposet.PhantomWeight.ofHodge_nu` prove that all three valid
  Hodge operations commute with the quotient encoding.
- `KLSposet.SteinbergToBarsottiTate` formalizes the displayed
  `f - 1` step cyclic `nu` chain from a theta preimage of Steinberg to the
  Barsotti--Tate translation class. Its principal theorem is
  `KLSposet.PBoundedHodgeType.steinbergToBarsottiTate_nuChain`;
  the proof determines the unique source coordinates, follows an explicit
  moving-zero phantom state through every valid operation, telescopes the
  translation exponent, and lifts the resulting chain back to bounded Hodge
  types.
- `KLSposet.HodgeMain` completes `thm:Zss` at the level of
  bounded Hodge types. It proves the exact equality classification, including
  the common-exponent Barsotti--Tate/Steinberg exception; lifts the simple-cover
  classification to actual valid Hodge operations; and gives the precise
  simplicity criteria for `mu`, `theta`, and `nu`. The principal packaged
  result is `KLSposet.hodgeSemisimpleSupport_theorem`.
  The monomorphic alias
  `KLSposet.hodgeSemisimpleSupport_theorem_type0` has the same
  result for ordinary `Type 0` carriers and is listed as the final audit target
  so its printed theorem name contains no universe suffix.
- `KLSposet.Profile` implements profiles of both niveaux as a
  single tagged type. Niveau-two profiles carry the complementary-shift
  condition as part of their constructor. The module also defines profile
  complement, the niveau-dependent index type, membership, indicator, sign,
  and the absolute-value-one property of profile signs.
- `KLSposet.Characters` implements cyclic exponent
  representatives for fundamental characters, their Frobenius recurrences,
  periodic extension of phantom coordinates, and the ordered exponent pair
  attached to a phantom weight and profile. The local Galois construction is
  out of scope under Instruction 0002. Its exact combinatorial content is
  represented by `KLSposet.FundamentalCharacterSystem`, and
  `KLSposet.cyclicFundamentalCharacterSystem` supplies a
  concrete finite cyclic model whose primitive base characters have the exact
  required orders and norm relation. The theorem
  `KLSposet.FundamentalCharacterSystem.niveauOneExactOrder`
  records the niveau-one exact-order property as an explicit named proof
  dependency. The indexed
  characters and both Frobenius recurrences are derived from those bases, and
  finite-product lemmas prove that the actual ordered character formula is
  represented by the ordered residue-class exponent formula. The norm relation
  now gives an exact equality between each niveau-one exponent character and
  the niveau-two character of its canonical `(q + 1)`-lift. Consequently, an
  actual character-pair equality between opposite niveaux yields equality of
  both explicit doubled-cycle exponents. It now also proves the combinatorial
  consequence of `rem:same-f`: complementary niveau-two profile sums are
  exchanged by multiplication by `p ^ f`, while niveau-one lifts are fixed,
  so equality between opposite-niveau pairs forces both pairs to be scalar.
  The module also records scalarity of an ordered character pair as equality
  of its two components.
- `KLSposet.Semisimples` defines the combinatorial
  semisimple-character set as the range of the ordered character pair over all
  profiles, together with its profile-witness membership characterization.
- `KLSposet.Carry` implements the core cyclic carry lattice
  used in `lem:carry-equation`. It proves that the manuscript's displayed
  congruences follow in both niveaux from equality of actual ordered character
  pairs, by first proving equality of their exact residue-class exponents. It
  identifies the congruence difference with the signed weighted carry residue
  and proves that the manuscript's integer Horner sum casts to exactly that
  residue. Thus actual ordered character equality produces the unique integral
  cyclic solution in both niveaux. The module derives anti-periodicity of the
  niveau-two signed input from profile complementarity and periodic phantom
  coordinates, then proves `x (i + f) = -x i` for every niveau-two carry. It
  also constructs the integral half-difference for two profile witnesses
  at each fixed niveau, proves that half-difference lies in the same carry
  lattice, and deduces profile-independent carry parity within each niveau,
  both from exponent equality and directly from actual character equality. An
  exact doubled-cycle weighted-sum identity now implements periodic extension
  and multiplication by `q + 1`; it places the mixed-niveau half-difference in
  the doubled carry lattice and proves cross-niveau carry parity, again with an
  actual-character-equality wrapper. The module also formalizes the finite
  maximum-norm arguments giving
  `abs x_i <= 2` when `p > 3`, `abs x_i <= 3` when `p >= 3`, rigidity of the
  boundary value three at `p = 3`, and the sharp scalar bound
  `abs x_i <= 1` when the input is bounded by `p`. It now also defines the
  signed profile inputs at both niveaux, proves their sharp `2p` bounds,
  translates the boundary inputs `6` and `-6` into the constant-three and
  full/empty-profile alternatives, rules the boundary out for niveau two,
  evaluates the full constant-three profile sum as `(3^f - 1) / 2`, and
  proves the exact determinant twist in the exceptional branch from both
  exponent equality and actual ordered character equality. It further proves
  that the only same-niveau exceptional witnesses are the full/empty pair in
  niveau one and that no niveau-two witness exists. A reduction modulo
  `3^f + 1`, together with anti-periodicity and sharp signed-ternary bounds,
  now excludes all mixed-niveau exceptional witnesses as well. Consequently,
  the two exceptional semisimple-character sets are proved incomparable,
  completing `rem:exceptional-case`. The module also completes
  `rem:all-zero` in both niveaux: zero carries identify the coordinates and
  profile sums, while actual character-pair equality recovers equality of the
  determinant exponents (using the norm lift and exact character order in
  niveau two), hence equality of the phantom weights. Finally, the scalar
  character-pair corollary is complete: at both niveaux the selected and
  complementary profile sums agree, producing a unique carry bounded by one;
  the niveau-two carry is anti-periodic across the half-period. Work on the
  niveau-two criterion is complete. Every noncritical scalar niveau-one carry
  has a zero coordinate. Translating a half-cycle seam to follow that zero,
  the module constructs the complementary doubled profile and proves the
  displayed carry equation `eq:niveau2-scalar`. It then identifies the
  selected-exponent difference as a carry truncated to one translated sheet;
  its zero weighted residue proves both canonical lift identities and equality
  of the actual ordered character pairs. The critical case admits no doubled
  witness. In the reverse direction, every bounded anti-periodic scalar
  niveau-two carry has a zero coordinate. Reading an arbitrary complementary
  profile on the translated half-cycle after that zero and truncating the
  doubled carry proves both reverse canonical lift identities. Hence every
  scalar niveau-two witness has an equal niveau-one witness for the same
  phantom weight, completing `rem:same-f`. The module also defines the general reduction from the doubled
  niveau-two exponent ring modulo `p ^ f + 1`, proves that canonical
  niveau-one lifts vanish there, and shows that an actual cross-niveau
  character-pair equality forces the niveau-two selected profile sum to vanish
  under this reduction. Complementary halves of a critical target profile now
  give an exact decomposition of its doubled weighted sum. The surviving
  first-half term is `(p - 1)` times a nonzero signed-unit Horner expansion
  whose size is strictly below the modulus. Thus the critical profile sum is
  nonzero after reduction, excluding every cross-niveau target witness. Raw
  semisimple-character-set containment consequently supplies niveau-one target
  witnesses for every niveau-one source profile. For a normalized critical
  target, the empty and singleton witnesses force determinant divisibility and
  the zero-or-`p - 1` coordinate dichotomy. Reversing the cyclic indices turns
  the critical profile sums into ordinary finite base-`p` digit values. The
  singleton congruences make the normalized target support disjoint from the
  source `p - 1` support, while the determinant congruence forces the former
  support to be empty and the latter to be empty or full. Subtracting the
  target determinant twist before this argument and restoring it afterward
  proves the full unramified-or-critical classification. The resulting
  unramified-to-critical support inclusion is also proved strict and simple:
  a non-scalar critical niveau-two pair witnesses strictness, and the critical
  target classification excludes any intermediate support set. It now also proves the bounded
  base-`p` digit congruence
  used at the start of `prop:critical-target`: congruence modulo
  `1 + p + ... + p^(f-1)` forces the difference of `{0,1,2}`-digits and
  `{0,1}`-digits to be constant. It also proves the next arithmetic
  consequences in that proposition: a bounded coordinate vanishing modulo
  `p - 1` is zero or `p - 1`; the singleton congruences make the normalized
  target support disjoint from the source support; and the determinant
  congruence makes the former empty and the latter empty or full. It now also
  proves the intervening niveau-one exponent bridge: critical target profile
  sums vanish after reduction modulo `p - 1`, so empty and singleton exponent
  witnesses force the source determinant exponent to vanish and every source
  coordinate to be zero or `p - 1`. Critical niveau-two profile pairs are now
  proved non-scalar independently of a niveau-one comparison.
- `KLSposet.Pinning` defines the compatible-profile set
  `P(sigma, sigma')` by same-niveau equality of actual ordered character
  pairs. A pinning chooses one such target profile for every compatible source
  profile. The module packages the two niveau-specific carry equations over
  the profile-dependent index type and defines each pinned carry from the
  unique-existence theorem already proved in `KLSposet.Carry`,
  with explicit equation and uniqueness theorems. Under containment in a
  noncritical target, every source profile now has a same-niveau target witness.
  Under containment in a critical target, compatibility is equivalent to not
  being a scalar niveau-two source profile. These results complete both
  branches of `cor:contain-profiles`. The module now also extracts the pinned
  target carriers and their unique carries separately at both niveaux,
  periodically extends the empty-profile carry to doubled indices, and defines
  the manuscript's paired half-sum and half-difference variables. Same- and
  cross-niveau carry parity prove that both halves are integral. The sharp
  carry bounds show that both paired variables lie in `[-2, 2]` unless the two
  phantom weights form the unique constant-three, half-period-twist
  exceptional pair from the carry lemma. At both niveaux, adding and
  subtracting the pinned equation from the periodically interpreted empty
  equation gives the manuscript's displayed sum and difference equations;
  equality or opposition of the two target signs then gives the pointwise
  alternative in `lem:alt`. The alternatives are normalized according to
  profile membership, the bounded homogeneous recurrence is forced to vanish,
  and nonexceptionality supplies the sharp carry bounds needed to deduce the
  manuscript's signs for the paired sum and difference from a negative base
  carry, without any separate bound hypotheses. For the niveau-one profile of
  strictly interior coordinates, these alternatives now exclude the adjacent
  coordinate pair `(1, p)` at every index with negative empty-profile carry,
  completing `lem:I-profile`. The proof of `lem:P-profile` includes both local
  propagation steps on its prescribed first half: a zero paired sum moves one
  coordinate backwards, and it moves forwards across a non-`p` coordinate
  while forcing that source coordinate to be zero. Its index-zero boundary
  analysis now also proves that the predecessor empty carry is `-1`, obtains
  the required sum-zero or difference-zero alternative, and restricts the
  corresponding pinned niveau-two carry to `-1` or `1`. The two propagation
  steps are iterated across the finite first half, and niveau-two carry
  anti-periodicity supplies the final contradiction in both boundary branches,
  completing `lem:P-profile`. The module now also completes
  `lem:x-negative-u-positive` and its displayed local alternative at both
  niveaux. A zero preceding paired sum and two negative base carries force a
  positive coordinate into the profile. In the three-index configuration,
  the successor alternative excludes the zero-sum branch, the difference
  branch gives predecessor difference one, and the predecessor alternative
  yields both coordinate identities. The exceptional constant-three case is
  handled by the previously proved full/empty profile classification, so the
  statements retain exactly the manuscript hypotheses.
- `KLSposet.SixCases` packages the four preliminary sign
  patterns of the empty-profile carry and proves that exactly one holds for
  every nonzero cyclic integer sequence. It refines the two boundary patterns
  into the manuscript's six named alternatives, representing the integer
  interval in case `(N.a)` by its natural length. For distinct phantom
  weights, `KLSposet.Pinning.pinnedEmptyCarry_not_all_zero`
  derives nonvanishing from `rem:all-zero`, and
  `KLSposet.Pinning.pinnedEmptyCarry_sixCases` gives the exact
  pinned specialization. The same module defines the natural-valued
  empty-carry cost and minimal pinnings, quantifying over all equivalent
  sources and all pinnings, and proves by well-ordering that a minimal pinning
  exists after replacing the source by an equivalent phantom weight. It also
  rewrites the empty-profile carry equation as the manuscript's absolute-value
  formula at a successor coordinate and excludes the three carry patterns in
  the first paragraph of `lem:minimal-reductions`. The comparison-pinning
  construction retains the same empty-profile target under an invertible
  operation, and
  `KLSposet.Pinning.emptyCarry_minimal_reductions` proves the
  complete labeled lemma by showing that `x_j - 1` for invertible `mu_j` and
  `x_j + 1` for invertible `nu_j` strictly lower the minimal carry cost. The
  theorem `KLSposet.Pinning.positiveCarry_classification` now
  completes the everywhere-positive branch of `thm:preliminaries`. It rules
  out the exceptional constant-three pair using containment, forces every
  positive carry to equal one, proves that the source coordinates are
  constantly zero or constantly one, and identifies the common determinant
  twist to obtain exactly the unramified/critical or
  Barsotti--Tate/Steinberg pair. The theorem
  `KLSposet.Pinning.positiveBoundary_zeroString` completes the
  positive-boundary branch. It represents the manuscript's least integer
  endpoint by a natural run length, proves that all carries in the run equal
  one and the exit carry equals zero, and propagates the endpoint source zero
  backward through the run using the minimality-dependent invertible-`mu`
  exclusion. The negative-boundary branch now includes the exact singleton
  alternative `KLSposet.Pinning.negativeBoundary_singleton_alternative`
  for `eq:Nb`. Its local follow-up theorems derive the target-coordinate bound,
  prove `d_j = -x_j` and `s_j = 0` when `u_j > 0`, analyze the successor
  alternatives, and prove `u_(j+1) = 0` from the contradiction at `j+2` for
  every cycle length at least three. In the separate length-two branch,
  `KLSposet.Pinning.negativeBoundary_two_cycle_configuration`
  derives `x_j = -1`, the source coordinates `(p - 1, 1)`, the target
  coordinates `(p, p - 1)`, and target profile `{j + 1}` under the hypothetical
  positive successor coordinate. The explicit complementary niveau-two
  witness in
  `KLSposet.Pinning.negativeBoundary_two_cycle_witness_incompatible`
  has incompatible adjacent bounded carry equations. Support containment and
  the resulting noncritical target convert any opposite-niveau target witness
  to the required niveau-two witness. Thus
  `KLSposet.Pinning.negativeBoundary_successor_zero` proves
  the positive-coordinate branch without assuming all profiles compatible.
  `KLSposet.Pinning.negativeBoundary_current_zero_successor_zero`
  proves the current-zero branch directly from the case-(N.b)
  no-positive-string condition, and
  `KLSposet.Pinning.negativeBoundary_noPositive_successor_zero`
  combines the branches to give `u_(j+1) = 0` for every cycle length at least
  two. Work on the everywhere-negative branch has now reached its final
  all-zero-coordinate subcase. The theorem
  `KLSposet.Pinning.negativeCarry_all_source_zero_coordinates`
  proves that every empty-profile carry is `-1`, every target coordinate is
  `p - 1`, and the pinned target profile is universal. The theorem
  `KLSposet.Pinning.negativeCarry_all_source_zero_classification`
  then uses the exact niveau-one character congruence to identify the common
  determinant parameter, obtaining precisely the unramified-to-critical pair.
  The preceding one-zero-coordinate branch now has its containment and scalar
  profile steps: every niveau-one profile is compatible, while an incompatible
  niveau-two profile supplied by `lem:P-profile` has a scalar source character
  pair. The resulting anti-periodic scalar carry is proved to vanish at both
  ends of the first half and to satisfy the manuscript's exact four-row table
  at every intervening index. A finite induction now iterates that table. Its
  only possible nonzero branch produces adjacent source coordinates `(1,p)`,
  contradicting the compatible interior-profile theorem. The translated
  doubled-profile theorems move this argument to the half-cycle beginning at
  any chosen zero coordinate. Thus no normalized `u_0 = 0` hypothesis remains:
  any zero source coordinate forces all source coordinates to vanish and gives
  the unramified-to-critical classification. The complementary all-positive
  source branch now has its local and constant-carry reductions as well.
  Every source coordinate satisfies `u_i = p + 1 + x_i`, so every carry is
  `-1` or `-2`; the constant cases are respectively the
  Steinberg-to-Barsotti--Tate pair and equality of two critical weights. If
  both values occur, there is a cyclic `(-2,-1)` transition, the cycle has
  length two, and the source and target coordinate pairs are exactly
  `(p,p-1)` and `(p-1,1)`. The rotated niveau-two profile selecting the two
  adjacent source coordinates has incompatible bounded carry equations.
  The finite complementary-profile checks in these two-cycle witnesses use
  kernel `decide`, so their proof terms remain directly printable by the
  declaration auditor without generated native-code helpers.
  Containment would nevertheless make it compatible (converting an
  opposite-niveau target witness because the target is noncritical), so the
  mixed case is impossible. Thus the all-positive branch is exactly the
  Steinberg-to-Barsotti--Tate pair under the distinctness hypothesis. The
  theorem `KLSposet.Pinning.negativeCarry_classification`
  combines both coordinate subcases and completes the everywhere-negative
  bullet of `thm:preliminaries`. Finally,
  `KLSposet.Pinning.preliminaries` assembles the four sign-case
  reductions under the six-alternatives section's standing distinctness and
  minimal-pinning hypotheses. It derives the singleton compatibility used in
  case `(N.b)` from support containment and directly states the complete
  labeled theorem. The subsequent theorem
  `KLSposet.Pinning.eq_iff_pinnedEmptyCarry_eq_zero` proves the
  manuscript's minimal-pinning remark: equality of the source and target is
  equivalent to vanishing of every empty-profile carry. Its forward direction
  compares with the identity pinning of cost zero, while its reverse direction
  uses the all-zero-carry identification. The two theorems
  `KLSposet.Pinning.criticalTarget_distinct_emptyCarry_constant`
  and
  `KLSposet.Pinning.zero_source_and_zero_emptyCarry_target_not_critical`
  complete `rem:key-critical`: a distinct source contained in a critical
  target is unramified, and the pinned empty carry is globally `1` or globally
  `-1`; hence a zero source coordinate together with any zero empty-carry
  coordinate rules out criticality of the target. The operation classifier
  `KLSposet.PhantomOperation` records the exact validity and
  invertibility conditions for `mu`, `theta`, and `nu`. The four theorems
  `KLSposet.Pinning.positiveBoundaryPositive_mu_validNoninvertible`,
  `KLSposet.Pinning.positiveBoundaryZero_theta_validNoninvertible`,
  `KLSposet.Pinning.negativeStringEnd_nu_validNoninvertible`, and
  `KLSposet.Pinning.negativeBoundary_theta_validNoninvertible`
  complete `rem:crucial`. They package the successor-zero conclusions from
  `thm:preliminaries`, the two minimality exclusions, and the negative-boundary
  target-coordinate bound into the four exact valid and non-invertible
  operation conclusions needed by `thm:key`.
- `KLSposet.Exponents` defines the tagged niveau-one and
  niveau-two values `KLSposet.profileLeftExponent` and
  `KLSposet.profileRightExponent`, together with the common
  determinant exponent `KLSposet.determinantExponent`. The
  theorem `KLSposet.profileExponents_add_eq_determinant` proves
  `L + R = d`, using the canonical `(q + 1)` lift at niveau two, and
  `KLSposet.profileCharacterPair_mul_eq_determinantCharacter`
  proves the resulting determinant equality for the actual character pair.
  The theorem
  `KLSposet.determinantExponent_eq_of_semisimpleCharacterSet_subset`
  then proves that containment of semisimple character sets forces equality
  of the two determinant exponents. Finally,
  `KLSposet.semisimpleCharacterSet_subset_iff_determinant_eq_and_left_subset_of_ne_critical`
  proves the determinant-and-left-exponent-set containment criterion for a
  noncritical target, while
  `KLSposet.semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset`
  proves the manuscript's remaining one-way implication for every target,
  including a critical one.
  The ranges `KLSposet.leftExponentSet` and
  `KLSposet.rightExponentSet` implement the manuscript's
  disjoint union of exponent sets across the two niveaux. Profile
  complementation exchanges the left and right exponents, and
  `KLSposet.leftExponentSet_eq_rightExponentSet` identifies
  their ranges. The three theorems
  `KLSposet.determinantExponent_mu`,
  `KLSposet.determinantExponent_theta`, and
  `KLSposet.determinantExponent_nu` prove that every valid
  elementary operation preserves the determinant exponent.
  `KLSposet.Profile.periodicSymmDiff` implements the
  manuscript's niveau-dependent symmetric-difference convention, and
  `KLSposet.leftExponentSet_subset_iff_complementary_choice_of_determinant_eq`
  proves that, under the common-determinant hypothesis, exponent-set
  containment can be checked on either profile in each complementary pair.
  The six theorems `KLSposet.profileLeftExponent_mu_niveauOne`,
  `KLSposet.profileLeftExponent_theta_niveauOne`,
  `KLSposet.profileLeftExponent_nu_niveauOne`, and their three
  `niveauTwo` counterparts prove the displayed operation-profile table at both
  niveaux. In the doubled-index proofs, half-period fibers pair to the
  canonical `(q + 1)` lift; the `nu` identity toggles both doubled lifts of the
  successor exactly as required by the manuscript's convention.
- `KLSposet.FourInclusions` begins the four local inclusion
  propositions. It proves the displayed case-(P.a) carry equation separately
  at both niveaux, then derives the interior target coordinate `p - 1` and the
  endpoint target coordinate `p` whenever the relevant carries are one and
  zero as in the manuscript. Two pure arithmetic rigidity lemmas show that an
  interior odd carry pair must be constantly `1` or constantly `-1`, with the
  matching profile sign, and that the endpoint carry is zero. The theorem
  `KLSposet.Pinning.paPositiveStringDichotomy` iterates those
  steps backwards across an arbitrary finite positive string and proves the
  manuscript's two constant-sign branches. Its niveau-one instantiation
  `KLSposet.Pinning.niveauOne_paPositiveStringDichotomy`
  derives the required target coordinates from the empty-profile carries,
  transfers parity to an arbitrary compatible profile, and converts the two
  sign branches into avoidance or containment of the full string by the
  target carrier. The doubled-index theorem
  `KLSposet.Pinning.niveauTwo_paPositiveStringDichotomy`
  proves the same result for niveau-two profiles, using periodic reduction to
  compare their carries with the empty niveau-one carry. The generic theorem
  `KLSposet.Pinning.paPositiveIntervalWeightedSum` proves that
  the resulting `p - 1` interior coefficients and terminal `p` coefficient
  telescope to the inverse power at the interval start; its two target-weight
  wrappers specialize this observation to the manuscript's niveau-one and
  niveau-two exponents. The finite set
  `KLSposet.Pinning.paCyclicInterval` realizes the manuscript's
  positive interval. Its terminal-zero hypothesis proves that the interval
  does not wrap, so its linear enumeration is injective and its niveau-one
  profile sum is exactly the telescoping inverse power. The niveau-one
  symmetric-difference lemmas then show that toggling this interval out of a
  containing carrier subtracts that inverse power, while toggling it into a
  disjoint carrier adds it. In niveau two, the periodic extension is the
  disjoint union of a chosen lift and its half-period translate. Complementary
  carriers contain exactly one of those lifts, and their two telescoping sums
  differ by multiplication by `p ^ f`. The resulting contained and disjoint
  toggle theorems therefore give exactly the manuscript's factor `1 - p ^ f`.
  The two theorems
  `KLSposet.Pinning.niveauOne_paAlternative` and
  `KLSposet.Pinning.niveauTwo_paAlternative` also complete the
  displayed `eq:Pa-alt`: the normalized paired-carry alternative and sharp
  nonexceptional bounds turn its homogeneous branch into two zero paired
  sums. These are the compiled inputs for the remaining start-of-string
  analysis in `prop:Pa`. The modified-profile branch now also includes the
  exact left-exponent identity at both niveaux. At niveau two the proof
  toggles both half-period lifts and combines their coefficients `p` and
  `p - 1` with the local `mu` change, leaving precisely the required
  one-unit fundamental-exponent difference.
- `KLSposet.Basic` is the base namespace module.
- `KLSposet` is the root module and imports the current complete
  development.

The detailed source-order coverage inventory is maintained in
`coordination/FORMALIZATION_MAP.md`. The core carry lemma, including its
exceptional `p = 3` determinant twist, is now complete. The direct exclusion
of every same- and mixed-niveau exceptional profile witness is complete, as is
the resulting noncontainment statement for the full semisimple-character sets.
The all-zero-carry identification and scalar-carry corollary are complete at
both niveaux. The niveau-two criterion is complete in both directions. The
digit lemma and its support-set consequences in the critical-target
proposition are complete, as is the reduction of niveau-one empty and
singleton exponent witnesses to the zero-or-`p - 1` coordinate classification.
The critical niveau-two profile sum is now nonzero under the new reduction,
opposite-niveau witnesses are excluded directly in the original character-pair
set, and same-niveau witnesses are extracted from containment. The normalized
support congruences, determinant relation, and arbitrary twist restoration now
complete `prop:critical-target` in
`KLSposet.criticalTarget_subset_classification`. It also proves
the unlabeled line-940 consequence in
`KLSposet.unramified_critical_semisimpleCharacterSet_simple`.
The compatible profiles, pinnings, and canonical pinned carry data at lines
966--973 are complete in `KLSposet.Pinning`. The scalar
niveau-two-to-niveau-one conversion completes `rem:same-f`, and both the
noncritical and critical branches of `cor:contain-profiles` are complete.
The local negative-carry consequences `lem:x-negative-u-positive` and
`eq:u-pos-alt-1` are also complete at both niveaux. The exhaustive four- and
six-case division at lines 1065--1081 is complete in
`KLSposet.SixCases`. The minimal-pinning definition and its
existence-after-replacement convention at lines 1086--1090 are complete there
as well. The complete `lem:minimal-reductions`, including both
minimality-dependent invertible-operation exclusions, is now complete. The
everywhere-positive and positive-boundary cases of `thm:preliminaries` are
also complete. Its labeled local alternative `eq:Nb` is complete, and the
complete negative-boundary argument proves `u_(j+1) = 0` for every `f >= 2`,
using support containment and the explicit niveau-two witness in the
exceptional `f = 2` positive-coordinate branch, together with the definitional
current-zero branch. In the everywhere-negative case, the terminal
all-zero-coordinate classification is complete. For the preceding propagation
argument, containment-to-scalarity, the two zero boundary carries, and the
four-row first-half carry table are complete. The table iteration and its
`lem:I-profile` contradiction are complete on the translated half-cycle
beginning at any chosen zero coordinate. In the all-positive-coordinate
subcase, the coordinate formula, carry dichotomy, both constant-carry
classifications, mixed-transition existence, forced two-cycle result, and
exact mixed coordinate configuration compile. The explicit rotated
niveau-two witness now excludes that two-cycle, completing the all-positive
branch. The arbitrary-zero and all-positive classifications are assembled in
the complete everywhere-negative bullet, and all four bullets are now
assembled in `KLSposet.Pinning.preliminaries`. The determinant
and complement reductions and the operation-profile table preceding the three
residual membership bullets at lines 1291--1298 are complete at both niveaux.
The signed pinned-carry construction and its two-value theorem
`KLSposet.Pinning.signedPinnedCarries_atMostTwo` now complete
`lem:two-values`: in the uniform doubled-index model, among any three
compatible profiles two signed pinned carries agree at each coordinate. The
displayed `eq:Pa-carry` and its immediate interior and endpoint consequences
now compile at both niveaux in `KLSposet.FourInclusions`. The
finite arithmetic iteration and `eq:Pa-alt` now compile there as well. The
profile-specific interval instantiation and its target-carrier conclusion are
complete at both niveaux, as is the target-coordinate weighted-sum identity.
The concrete niveau-one interval enumeration and both target-profile toggle
branches are complete, as are the corresponding doubled-index periodic
extension and its two toggle branches. The start-of-string arithmetic and the
two predecessor cases compile at both niveaux. In the zero-predecessor case,
the periodically interpreted modified profile cannot select the initial
target coordinate: otherwise its preceding carry is `-2`, while the empty and
original profiles give the other two forbidden signed-carry values `0` and
`2`, contradicting `signedPinnedCarries_atMostTwo`. The niveau-one hard-profile
case is now assembled by
`KLSposet.Pinning.niveauOne_paHardProfileExponentWitness`, which
constructs an explicit compatible target profile with the same left exponent
in every predecessor-carry and positive-string-sign branch. Its doubled-index
analogue
`KLSposet.Pinning.niveauTwo_paHardProfileExponentWitness` now
does the same at niveau two, including the periodic singleton and interval
toggles and their half-period exponent contribution. The complementary-choice
and determinant assembly is complete in
`KLSposet.Pinning.pa_mu_support_subset_of_unitCarryString`.
The direct theorem `KLSposet.Pinning.pa_mu_support_subset`
proves the positive-string assertion of `prop:Pa`, and
`KLSposet.Pinning.pa_mu_support_subset_of_minimalPositiveBoundary`
proves its minimal-pinning case-(P.a) conclusion. The next source focus is
`prop:Pb` and the corresponding `theta_j` support containment. Its first
checkpoint now proves the exact empty-profile start and endpoint target data
in `KLSposet.Pinning.niveauOne_pbBaseStartTargetCoordinate`
and
`KLSposet.Pinning.niveauOne_pbBaseEndpointTargetCoordinate`.
The niveau-one operation bridge
`KLSposet.profileLeftExponent_theta_niveauOne_of_mem_mem` also
shows that a profile containing both adjacent indices acquires precisely the
local inverse-power term printed in the proof. Its doubled-index analogue
`KLSposet.profileLeftExponent_theta_niveauTwo_of_mem_mem`
proves that the gain is the difference between the selected fundamental
exponent and its half-period translate, which is the manuscript's
`(1 - q) p^{-j}`. Finally,
`KLSposet.Pinning.niveauOne_pbStartCarryDichotomy` and
`KLSposet.Pinning.niveauTwo_pbStartCarryDichotomy` use the
normalized paired-carry alternatives to prove that every relevant profile has
zero predecessor carry and current carry `-1` or `1`. At the opposite end,
`KLSposet.Pinning.niveauOne_pbEndpointCarryZero` and
`KLSposet.Pinning.niveauTwo_pbEndpointCarryZero` combine
carry parity with the bounded endpoint rigidity theorem to force the terminal
carry to vanish for every compatible profile. The complete source-authored
dependency closure of the current P.b checkpoint is now audited in the map
and source. The general signed target-profile changes compile in
`KLSposet.Pinning.niveauOneProfileSum_symmDiff_eq_add_signed`
and
`KLSposet.Pinning.niveauTwoProfileSum_symmDiff_eq_add_signed`:
an arbitrary symmetric-difference toggle adds precisely the target
coordinates on the toggled set, weighted by their original profile signs.
The generic arithmetic identity
`KLSposet.Pinning.pbCarryIntervalWeightedSum` and the
non-wrapping enumeration
`KLSposet.Pinning.translationExponent_paCyclicInterval`
now telescope those signed coordinates along the P.b interval. Their direct
niveau-one and niveau-two applications are
`KLSposet.Pinning.niveauOne_pbSignedIntervalWeightedSum` and
`KLSposet.Pinning.niveauTwo_pbSignedIntervalWeightedSum`.
The negative-start singleton branch is also evaluated at both niveaux by
`KLSposet.Pinning.niveauOne_pbSingletonToggle` and
`KLSposet.Pinning.niveauTwo_pbPeriodicSingletonToggle`.
At niveau one these ingredients are now assembled in
`KLSposet.Pinning.niveauOne_pbProfileExponentWitness_of_carries`:
the positive branch toggles the full carry interval, while the negative carry
forces target omission at the initial coordinate and uses the singleton
toggle. The doubled-index endpoint identity
`KLSposet.Pinning.niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints`
and its periodic consequence
`KLSposet.Pinning.niveauTwo_pbSignedPeriodicIntervalWeightedSum`
show that the half-period translate contributes with the opposite sign. They
are assembled in
`KLSposet.Pinning.niveauTwo_pbProfileExponentWitness_of_carries`,
whose output carrier remains complementary in both branches. The common
profile-complementation and determinant assembly now compiles in
`KLSposet.Pinning.pb_theta_support_subset_of_profileExponentWitnesses`:
assuming the two concrete carry witnesses, it combines the hard-profile
branches with the unchanged theta table rows and proves semisimple support
containment. The direct theorem
`KLSposet.Pinning.pb_theta_support_subset` normalizes the
printed positive empty-profile carry interval, constructs those witnesses at
both niveaux, and proves the first assertion of `prop:Pb`. Finally,
`KLSposet.Pinning.pb_theta_support_subset_of_minimalPositiveBoundary`
uses case (P) of the preliminaries theorem to prove the proposition's
minimal-pinning assertion. The formalization of `prop:Na` now begins with the
two arithmetic normalization lemmas
`KLSposet.Pinning.naNegativeCarryStep` and
`KLSposet.Pinning.naNegativeString_normalize`. They prove the
first reduction in its proof: a negative carry followed by a zero source
coordinate cannot equal `-2`, so all nonterminal carries in the printed
negative string equal `-1`, while the sharp bound leaves the terminal carry
equal to `-1` or `-2`. The next inference is implemented by
`KLSposet.Pinning.naPairedZeroAlternative_propagates` and
`KLSposet.Pinning.naPairedCarry_eq_or_eq_neg_on_zeroString`.
They prove that the zero-sum and zero-difference branches supplied at each
zero source coordinate cannot switch along the interval: a switch would make
the shared nonzero base carry vanish. Thus an arbitrary profile's carry is
uniformly the base carry or uniformly its negative from the predecessor of
the string through its endpoint. The concrete specializations
`KLSposet.Pinning.niveauOne_naPairedCarry_eq_or_eq_neg_on_zeroString`
and
`KLSposet.Pinning.niveauTwo_naPairedCarry_eq_or_eq_neg_on_zeroString`
now establish the abstract theorem's decomposition, normalized-alternative,
and boundedness hypotheses directly for the actual pinned carries at both
niveaux. The next hard-profile step is implemented by
`KLSposet.Pinning.niveauOne_naToggledProfileCarryDichotomy`
and
`KLSposet.Pinning.niveauTwo_naToggledProfileCarryDichotomy`.
They construct the manuscript's toggled profile `J^-`, prove its compatibility
and omitted successor coordinate, preserve the full interval carry dichotomy,
and classify a terminal carry unequal to `-1` as `1`, `-2`, or `2`. The
inverse-power telescopes immediately
preceding `eq:Na-eq` are now captured by
`KLSposet.Pinning.naCarryIntervalWeightedSum` and
`KLSposet.Pinning.naCarryIntervalWeightedSum_withEndpoint`.
Starting from a zero predecessor carry, the first identifies the weighted sum
through the zero string with the negative terminal carry at its terminal
weight. The second includes the following positive source coordinate and
proves that the preceding carry cancels, leaving the positive coordinate minus
the new terminal carry at the successor weight. The first immediate branch,
where the terminal toggled carry is `-1`, is now realized concretely by
`KLSposet.Pinning.niveauOne_naTerminalNegOneSignedIntervalWeightedSum`
and
`KLSposet.Pinning.niveauTwo_naTerminalNegOneSignedPeriodicIntervalWeightedSum`.
The resulting pinned profile-left-exponent witnesses are
`KLSposet.Pinning.niveauOne_naTerminalNegOnePinnedProfileExponentWitness`
and
`KLSposet.Pinning.niveauTwo_naTerminalNegOnePinnedProfileExponentWitness`.
They toggle the signed target interval and identify its contribution with the
correction in `eq:Na-bridge`. The second immediate branch, where the first
positive source coordinate minus its toggled carry equals `p`, is packaged
first by
`KLSposet.Pinning.naSignedIntervalWeightedSum_withEndpoint`.
The no-wrap consequences are proved by
`KLSposet.Pinning.naEndpointP_length_lt_period` and
`KLSposet.Pinning.niveauTwo_naEndpointP_length_lt_period`:
wrapping would identify the endpoint with the zero-carry start or its
half-period translate and force the strictly bounded coordinate to equal
`p`. The resulting signed interval identities are
`KLSposet.Pinning.niveauOne_naEndpointPSignedIntervalWeightedSum`
and
`KLSposet.Pinning.niveauTwo_naEndpointPSignedPeriodicIntervalWeightedSum`,
and their concrete pinned profile witnesses are
`KLSposet.Pinning.niveauOne_naEndpointPPinnedProfileExponentWitness`
and
`KLSposet.Pinning.niveauTwo_naEndpointPPinnedProfileExponentWitness`.
Thus both immediate telescope branches now produce the exact correction in
`eq:Na-bridge` at both niveaux. The labeled endpoint
alternative `eq:Na-eq` is now formalized by
`KLSposet.Pinning.naEndpointAlternative`: starting from the
raw disjunction supplied by `lem:alt`, the sharp bounds on paired differences
and `p ≥ 3` force both differences in its homogeneous branch to vanish. Its
actual-pinning specializations are
`KLSposet.Pinning.niveauOne_naEndpointAlternative_of_pinnedCarries`
and
`KLSposet.Pinning.niveauTwo_naEndpointAlternative_of_pinnedCarries`.
They obtain the normalized alternative and nonexceptional bounds internally
for an omitted endpoint coordinate at the relevant niveau. The
nu-operation exponent bridge `eq:Na-bridge` is formalized at both niveaux by
`KLSposet.Pinning.niveauOne_naExponentBridge` and
`KLSposet.Pinning.niveauTwo_naExponentBridge`. The first proves
the successor-toggle identity with its inverse-power correction directly from
the valid `nu` operation. The second proves the complementary periodic toggle
and rewrites its correction as the difference of the two doubled fundamental
exponents. The homogeneous endpoint
branch has additionally been eliminated by
`KLSposet.Pinning.naDifferenceEndpointBranch_impossible`: it
derives the manuscript's forced `p - 1` and `-2` values, propagates the
auxiliary carry `-2` once more, and contradicts the sharp bound in the next
carry equation. Its concrete niveau-one realization
`KLSposet.Pinning.niveauOne_naDifferenceEndpointBranch_impossible_of_pinnedCarries`
constructs the singleton auxiliary profile selecting the next coordinate,
obtains its compatibility from support containment, uses the no-switch
dichotomy along the zero string, and supplies all endpoint equations and
sharp bounds to that abstract contradiction. The doubled-index realization
`KLSposet.Pinning.niveauTwo_naDifferenceEndpointBranch_impossible_of_pinnedCarries`
does the same with a shifted complementary auxiliary profile: it omits the
endpoint, selects its successor on the chosen sheet, derives compatibility
from noncritical support containment, and applies the niveau-two carry
equations. The non-homogeneous branch is now captured abstractly by
`KLSposet.Pinning.naSumEndpointBranch_values`. Its concrete
niveau-one and niveau-two assemblies,
`KLSposet.Pinning.niveauOne_naSumEndpointBranch_values_of_pinnedCarries`
and
`KLSposet.Pinning.niveauTwo_naSumEndpointBranch_values_of_pinnedCarries`,
apply the actual endpoint alternatives, rule out their homogeneous branches
via the corresponding compiled profile contradictions, and return the forced
source, target, base-carry, toggled-carry, and target-omission values. The
subsequent steps are
`KLSposet.Pinning.naNextCoordinate_not_omitted` and
`KLSposet.Pinning.naFinalProfileCarry_values`. These determine
the unique endpoint values, prove membership of the next coordinate, apply
the three-value form of `lem:two-values`, and solve the final carry equation.
The first concrete profile witness is now
`KLSposet.Pinning.niveauOne_naFinalProfileExponentWitness`.
It applies the actual `nu` operation and `profileLeftExponent`, and uses
`KLSposet.Pinning.niveauOne_naTargetSingletonToggle` to toggle
the omitted target successor coordinate whose value is `p - 1`. The analogous
complementary-profile calculation now compiles in
`KLSposet.Pinning.niveauTwo_naFinalProfileExponentWitness`,
using `KLSposet.Pinning.niveauTwo_naTargetPeriodicSingletonToggle`
for the target's paired half-period toggle. The specializations
`KLSposet.Pinning.niveauOne_naFinalPinnedProfileExponentWitness`
and
`KLSposet.Pinning.niveauTwo_naFinalPinnedProfileExponentWitness`
now obtain the required source-target exponent equality from the actual
pinning targets. The common determinant/complementary-profile assembly is
implemented by
`KLSposet.Pinning.na_nu_support_subset_of_profileExponentWitnesses`:
given the two hard-profile witnesses, it handles every unchanged `nu` table
row and proves semisimple support containment. The retained-terminal variant
`KLSposet.Pinning.naFinalProfileCarry_values_with_terminal`
now matches the actual final carry equation. At niveau one,
`KLSposet.Pinning.niveauOne_naFinalTargetOmission_of_pinnedCarries`
uses the empty, toggled, and final compatible profiles in
`signedPinnedCarries_atMostTwo`, together with parity and the sharp carry
bound, to force the successor carry to vanish and the pinned target sign to
be `1`. Consequently
`KLSposet.Pinning.niveauOne_naFinalPinnedProfileExponentWitness_of_pinnedCarries`
feeds the resulting target omission directly into the concrete exponent
connector. The doubled-index argument now compiles in
`KLSposet.Pinning.niveauTwo_naFinalTargetOmission_of_pinnedCarries`:
it compares the periodically interpreted empty-profile carry with the two
complementary niveau-two profiles, then applies their actual doubled carry
equations. Its output feeds
`KLSposet.Pinning.niveauTwo_naFinalPinnedProfileExponentWitness_of_pinnedCarries`,
which constructs the complementary target profile and exact left-exponent
witness.

The hard-profile case splits are now closed by
`KLSposet.Pinning.niveauOne_naPinnedProfileExponentWitness`
and
`KLSposet.Pinning.niveauTwo_naPinnedProfileExponentWitness`.
Each constructs the manuscript's toggled profile and dispatches the
terminal-`-1`, endpoint-`p`, and residual endpoint-value branches. In the
residual branch the next-coordinate carry equation proves the required source
profile membership before the final pinned-profile witness is applied.
`KLSposet.Pinning.naNegativeString_length_lt_period` supplies
the no-wrap inequality directly from the initial zero carry and subsequent
nonzero carries. Finally,
`KLSposet.Pinning.na_nu_support_subset` formalizes the full
statement of `prop:Na`: it derives nonexceptionality, target noncriticality,
the terminal carry alternatives, and the no-wrap bound from the proposition's
hypotheses, instantiates both hard-profile families, and invokes the common
support-containment criterion. Its final minimal-pinning clause is implemented
by
`KLSposet.Pinning.na_nu_support_subset_of_minimalNegativeBoundaryReachesPositive`.
This theorem consumes the named case-(N.a) six-case witness, extracts its
finite negative zero-source string, applies `emptyCarry_minimal_reductions` to
rule out endpoint value `p`, and invokes the general support theorem at the
last zero coordinate.

`lem:Nb-zero-string` is formalized by
`KLSposet.Pinning.nb_zero_string`.  Its propagation core,
`KLSposet.Pinning.niveauTwo_nbZeroString_of_separatingProfile`,
places the negative carry interval on a doubled cycle with a separating
profile, proves inductively that the paired sum stays zero, excludes positive
coordinates at interior negative carries using the paired sign theorem, and
excludes a positive coordinate at the terminal zero carry by applying the
normalized alternative once more at its successor.  The direct theorem
derives the initial empty carry `-1`, rules out a critical target from the zero
successor coordinate and zero predecessor carry, constructs the shifted
complementary niveau-two profile, forces its initial carry to `1`, and
transports the core's doubled-cycle conclusion back to the manuscript's
interval.  The shifted construction treats the singleton and cyclic
wraparound cases uniformly.

The first internal claim of `prop:Nb`, `eq:Nb-zero-interval`, is formalized by
`KLSposet.Pinning.nb_zero_interval`.  Its helper
`KLSposet.Pinning.nbFirstZeroAfterNegativeBoundary` constructs
the least later zero of a nonpositive cyclic carry sequence, proves that its
distance is positive and shorter than the period, and makes every intervening
carry strictly negative.  The interval theorem then handles the manuscript's
three source-coordinate branches: it applies `nb_zero_string` when the initial
coordinate is positive, uses the global zero hypothesis directly, or uses the
finite interval ending just before the least later positive coordinate.

The direct support-containment assertion of `prop:Nb` is implemented by
`KLSposet.Pinning.nb_theta_support_subset`.  The helpers
`KLSposet.Pinning.nbBaseStartCoordinates` and
`KLSposet.Pinning.niveauOne_nbBaseEndpointTargetCoordinate`
prove the printed base-carry and target-coordinate values at the two ends of
the negative interval.  For an arbitrary compatible profile,
`KLSposet.Pinning.niveauOne_nbStartCarryAlternative` and
`KLSposet.Pinning.niveauTwo_nbStartCarryAlternative` give the
two start-carry branches, while the corresponding `nbEndpointCarryZero`
theorems force terminal carry zero.  The two
`nbProfileExponentWitness_of_carries` declarations realize the target toggle:
the exceptional negative branch toggles the initial singleton, and the
positive branch toggles the remaining zero interval, periodically at niveau
two.  These witnesses feed the common determinant/complementary-profile
criterion and yield the claimed theta support inclusion.  The final
minimal-pinning specialization is
`KLSposet.Pinning.nb_theta_support_subset_of_minimalNegativeBoundaryNoPositive`.
Its helper `KLSposet.Pinning.nbMinimalThetaValid` combines the
preliminaries with the negative-boundary carry equation to obtain a valid
non-invertible theta operation.  The finite-cycle lemma
`KLSposet.Pinning.nbCases_of_noNegativeString` then turns the
absence of a case-(N.a) string into exactly the three coordinate alternatives
required by the direct theorem.  This completes `prop:Nb`.

`KLSposet.StrictOperations` proves that valid non-invertible
operations give proper support inclusions.  The reusable
theorem
`KLSposet.boundedCyclicCarry_existsUnique_of_translationExponent_eq_zero`
packages the manuscript's bounded cyclic carry observation: a zero weighted
residue with coordinates in `[-p, p]` has a unique integral carry, all of
whose coordinates lie in `[-1, 1]`.  The declarations
with prefixes
`KLSposet.muStrictWitness`,
`KLSposet.thetaStrictWitness`, and
`KLSposet.nuStrictWitness` complete the arithmetic part of all
three strictness witnesses.  They show that the niveau-one singleton profile
`{j + 1}` for `mu_j`, and the empty profile for `theta_j` and `nu_j`, produce
left exponents outside the source left-exponent set under exactly the valid
non-invertible coordinate hypotheses.  The common connector
`KLSposet.semisimpleCharacterSet_ssubset_of_leftExponentWitness`
then turns such an exponent witness, together with a support inclusion, into
a proper support inclusion.  Complementary-profile case splits and explicit
coordinate toggles prove the general left-exponent and semisimple-support
inclusions for every valid `mu_j`, `theta_j`, and `nu_j`.  Consequently
`KLSposet.mu_semisimpleCharacterSet_ssubset` and
`KLSposet.theta_semisimpleCharacterSet_ssubset`, together with
`KLSposet.nu_semisimpleCharacterSet_ssubset`, give the three
unconditional strict inclusions.  The displayed actual ordered-pair witnesses
are formalized by the corresponding declarations ending in
`not_mem_semisimpleCharacterSet`.  Their common connector reduces a
hypothetical niveau-two source witness to an equal scalar niveau-one witness,
so the previously proved left-exponent exclusions apply without silently
restricting the source profile niveau.  This completes
`prop:strict-operations`.

`KLSposet.Main` now assembles the six case-dependent
conclusions of `thm:key`. The structure
`KLSposet.KeyConclusions` states all six implications
simultaneously, universally quantifying over every applicable boundary index
and every finite N.a interval witness, and separately records six-case
exhaustiveness. The theorem
`KLSposet.Pinning.key_all_cases` proves this complete result
under the stated minimal-pinning hypotheses. The earlier dependent
`KLSposet.KeyOutcome` and
`KLSposet.Pinning.key` retain one selected carry case and its
witnesses as auxiliary forms. In case N.a, both formulations tie the terminal
length to exactly the manuscript's operation index `j'`. This completes
`thm:key` faithfully even when different refined cases occur at different
indices and provides the next dependency for `thm:Zss-in-phantom`.

Part (i) of `thm:Zss-in-phantom` is complete. The theorem
`KLSposet.semisimpleCharacterSet_eq_of_invertibleStep` proves
equality for each generating invertible `mu` or `nu` step by combining the
valid-operation support inclusion with the explicit inverse operation. The
theorem `KLSposet.semisimpleCharacterSet_eq_of_equivalent`
extends this equality through reflexivity, symmetry, and transitivity of the
generated equivalence relation. The exceptional `if`-direction case is also
complete. `KLSposet.Profile.predecessorShift` and
`KLSposet.Profile.successorShift` cyclically reindex profiles
at both niveaux. The fundamental-character Frobenius recurrence identifies
the Steinberg profile sums and character pairs with the corresponding shifted
Barsotti--Tate data in both directions. Consequently,
`KLSposet.barsottiTate_semisimpleCharacterSet_eq_steinberg`
proves equality of the two full semisimple-character ranges for a common
determinant exponent. The declaration
`KLSposet.semisimpleCharacterSet_eq_of_equivalent_or_barsottiTate_steinberg`
packages these two cases as the forward implication.

For the converse,
`KLSposet.Pinning.eq_or_barsottiTate_steinberg_of_semisimpleCharacterSet_eq`
applies `KLSposet.Pinning.key` to an equality with a minimal
pinning. Its positive and negative outcomes contradict the strict
unramified-to-critical inclusion; the four boundary outcomes contradict the
strict inclusion for their valid non-invertible operation. The theorem
`KLSposet.PhantomWeight.eq_of_equivalent_of_all_coordinates_positive`
formalizes the final rigidity observation that no invertible operation can
enter or leave a phantom weight having no zero coordinate. Starting from the
canonical pinning, minimal-pinning existence and this rigidity result finish
the converse. The exact biconditional is
`KLSposet.semisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg`.

Part (ii) is also complete. The collection of all combinatorial support sets
is `KLSposet.semisimpleCharacterSetFamily`, and
`KLSposet.SimpleSupportInclusionClassification` states the
three valid-operation alternatives and the unramified-to-critical
alternative. The theorem
`KLSposet.simpleSupportInclusion_classification` passes a
simple inclusion to a minimal equivalent source, applies the selected-case
form of `thm:key`, and uses simplicity to identify the strict intermediate
operation support with the target.

Part (iii) now includes Instruction 0002's replacement for the manuscript's
stack-dimension argument. `KLSposet.PhantomWeight.zeroCount`
counts zero coordinates, is invariant under generated equivalence, and is
therefore well defined on a support set by the completed classification in
part (i). Exact formulas compute its change under each valid local operation.
The subtype `KLSposet.SemisimpleSupportSet` is finite; its
inclusion order refines every proper inclusion into covers, to which part
(ii) applies. Hence `KLSposet.semisimpleSupportZeroCount_lt_of_properInclusion`
proves that the invariant strictly decreases along every proper inclusion,
and `KLSposet.zeroCount_add_two_le_of_intermediate` gives a
drop of at least two whenever an intermediate support exists. The resulting
operation lemmas rule out an intermediate support for `mu_j` and force
`u_j = u_(j+1) = 0` for `theta_j` or `nu_j`; in that configuration the two
operations agree.

The first two steps of that local argument now compile. The predicate
`KLSposet.PhantomWeight.ThetaLocalConditions` packages the
four coordinates retained around `j`; invertible generators preserve those
conditions, commute with `theta_j`, and lift after theta. Induction over the
generated relation proves
`KLSposet.PhantomWeight.theta_equivalent_of_equivalent_at_local_zero_pair`,
the exact equivalence asserted in `eq:equiv-local-nu`. The niveau-one left
exponent is recorded as
`KLSposet.PhantomWeight.niveauOneLeftExponent`. Its explicit
theta formula and invariance under changing membership of the two zero
coordinates yield
`KLSposet.PhantomWeight.theta_niveauOneLeftExponent_range`,
which proves the three-translate set equality in
`eq:local-nu-coordinates`.

`KLSposet.FinalSimplicity` now formalizes the bounded cyclic
carry contradiction in lines 1861--1895. It evaluates the singleton `mu_k`
witness and the empty `theta_k` and `nu_k` witnesses, rewrites equality with
the three theta translates as a bounded carry, and proves that the local
shift coefficient must vanish. The existing strict-operation witness then
excludes the zero-shift case. Consequently none of the three explicit
witnesses can occur in the niveau-one exponent range of `theta_j` when the
operation index is away from the permitted `theta_j` or `nu_j` case.

The final cover assembly now also compiles. A finite cover chain supplies its
first cover above a hypothetical intermediate support. Part (ii) classifies
that cover, equality of source supports transports the local theta data to
its representative, and noncritical containment places the appropriate
explicit witness in the final theta exponent range. The three range-exclusion
theorems rule out the local-operation cases; equality with `theta_j` or
`nu_j` contradicts properness, and the critical case contradicts the
zero-count invariant. Thus
`KLSposet.PhantomWeight.theta_no_intermediate_of_localConditions`
proves the hard nonexceptional theta case. The manuscript-facing conclusions
`mu_simpleInclusion`, `theta_simpleInclusion_of_not_exceptional`, and
`nu_simpleInclusion_of_not_exceptional` show that every strict mu step is
simple and every theta or nu step outside the stated exceptional coordinate
pattern is simple.

The converse exceptional construction now completes part (iii). In the left
exceptional pattern, `leftExceptional_theta_factorization` identifies theta
with an invertible `mu_(j-1)` step followed by non-invertible `mu_j` and
`nu_(j-1)` steps. In the right pattern,
`rightExceptional_theta_factorization` gives the cyclically opposite
invertible `nu_(j+1)` step followed by non-invertible `nu_j` and
`theta_(j+1)` steps. The corresponding `*_has_intermediate` declarations
turn the invertible step into support equality and the other two steps into
strict inclusions. Finally `mu_simpleInclusion_iff`,
`theta_simpleInclusion_iff`, and `nu_simpleInclusion_iff` package the exact
operation-by-operation classification. Thus all three parts of
`thm:Zss-in-phantom` are complete in the combinatorial scope specified by
Instruction 0002.
