import KLSposet.Profile

set_option autoImplicit false

namespace KLSposet

/-- An abstract realization of the primitive niveau-one and niveau-two base
fundamental characters on an inertia group. The fields record their exact
orders and the normalization `(omega'_0) ^ (p ^ f + 1) = omega_0`; all indexed
fundamental characters and their Frobenius recurrences are derived below. -/
structure FundamentalCharacterSystem (p f : Nat) (I A : Type*) [Monoid I] [CommGroup A] where
  niveauOneBase : I →* A
  niveauTwoBase : I →* A
  niveauOne_period : ∀ g, (niveauOneBase g) ^ (p ^ f - 1) = 1
  niveauTwo_period : ∀ g, (niveauTwoBase g) ^ (p ^ (2 * f) - 1) = 1
  niveauOne_exactOrder :
    Function.Injective (fun e : ZMod (p ^ f - 1) ↦ niveauOneBase ^ e.val)
  niveauTwo_exactOrder :
    Function.Injective (fun e : ZMod (p ^ (2 * f) - 1) ↦ niveauTwoBase ^ e.val)
  niveauTwo_norm : ∀ g, (niveauTwoBase g) ^ (p ^ f + 1) = niveauOneBase g

/-- Source-comment-auditable alias for the exact-order field of a fundamental
character system. -/
theorem FundamentalCharacterSystem.niveauOneExactOrder
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (chars : FundamentalCharacterSystem p f I A) :
    Function.Injective
      (fun e : ZMod (p ^ f - 1) ↦ chars.niveauOneBase ^ e.val) :=
  FundamentalCharacterSystem.niveauOne_exactOrder chars

private theorem powerIndex_injective_of_orderOf_eq
    {G : Type*} [Monoid G] {n : Nat} [NeZero n] (a : G)
    (ha : orderOf a = n) : Function.Injective (fun e : ZMod n ↦ a ^ e.val) := by
  intro e e' heq
  apply ZMod.val_injective
  exact pow_injOn_Iio_orderOf (by simpa [ha] using e.val_lt)
    (by simpa [ha] using e'.val_lt) heq

/-- The factorization relating the orders of niveau-one and niveau-two
fundamental characters. -/
theorem fundamentalCharacterOrderFactorization (p f : Nat) :
    p ^ (2 * f) - 1 = (p ^ f - 1) * (p ^ f + 1) := by
  have hpow : p ^ (2 * f) = (p ^ f) ^ 2 := by
    rw [mul_comm, pow_mul]
  calc
    p ^ (2 * f) - 1 = (p ^ f) ^ 2 - 1 ^ 2 := by simp [hpow]
    _ = (p ^ f + 1) * (p ^ f - 1) := sq_tsub_sq _ _
    _ = (p ^ f - 1) * (p ^ f + 1) := mul_comm _ _

/-- The chosen niveau-two base character in the canonical finite cyclic
model. -/
def cyclicNiveauTwoBase (p f : Nat) :
    Multiplicative (ZMod (p ^ (2 * f) - 1)) →*
      Multiplicative (ZMod (p ^ (2 * f) - 1)) :=
  MonoidHom.id _

/-- The niveau-one base character in the canonical finite cyclic model; it is
the `(p ^ f + 1)`-st power of the niveau-two base. -/
def cyclicNiveauOneBase (p f : Nat) :
    Multiplicative (ZMod (p ^ (2 * f) - 1)) →*
      Multiplicative (ZMod (p ^ (2 * f) - 1)) :=
  (AddMonoidHom.mulLeft
    ((p ^ f + 1 : Nat) : ZMod (p ^ (2 * f) - 1))).toMultiplicative

/-- The canonical niveau-one generator has exact order `p ^ f - 1`. -/
theorem cyclicNiveauOneGeneratorOrder (p f : Nat) (hp : 1 < p) (hf : 0 < f) :
    orderOf (Multiplicative.ofAdd
      ((p ^ f + 1 : Nat) : ZMod (p ^ (2 * f) - 1))) = p ^ f - 1 := by
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp
  have hfactor := fundamentalCharacterOrderFactorization p f
  have hN : p ^ (2 * f) - 1 ≠ 0 := by
    rw [hfactor]
    exact Nat.mul_ne_zero (by omega) (by omega)
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hN, hfactor]
  have hgcd : Nat.gcd ((p ^ f - 1) * (p ^ f + 1)) (p ^ f + 1) = p ^ f + 1 := by
    simp
  rw [hgcd]
  calc
    (p ^ f - 1) * (p ^ f + 1) / (p ^ f + 1) =
        (p ^ f + 1) * (p ^ f - 1) / (p ^ f + 1) := by rw [mul_comm]
    _ = p ^ f - 1 :=
      Nat.mul_div_right (m := p ^ f + 1) (p ^ f - 1) (Nat.zero_lt_succ _)

/-- The canonical niveau-two generator has exact order `p ^ (2 * f) - 1`. -/
theorem cyclicNiveauTwoGeneratorOrder (p f : Nat) :
    orderOf (Multiplicative.ofAdd
      (1 : ZMod (p ^ (2 * f) - 1))) = p ^ (2 * f) - 1 := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- Every value of the canonical niveau-one character has period
`p ^ f - 1`. -/
theorem cyclicNiveauOne_period (p f : Nat)
    (g : Multiplicative (ZMod (p ^ (2 * f) - 1))) :
    (cyclicNiveauOneBase p f g) ^ (p ^ f - 1) = 1 := by
  change Multiplicative.ofAdd
      ((p ^ f - 1) • (((p ^ f + 1 : Nat) : ZMod (p ^ (2 * f) - 1)) * g.toAdd)) =
    Multiplicative.ofAdd 0
  congr 1
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  rw [← fundamentalCharacterOrderFactorization p f]
  rw [ZMod.natCast_self, zero_mul]

/-- Every value of the canonical niveau-two character has period
`p ^ (2 * f) - 1`. -/
theorem cyclicNiveauTwo_period (p f : Nat)
    (g : Multiplicative (ZMod (p ^ (2 * f) - 1))) :
    (cyclicNiveauTwoBase p f g) ^ (p ^ (2 * f) - 1) = 1 := by
  change Multiplicative.ofAdd ((p ^ (2 * f) - 1) • g.toAdd) = Multiplicative.ofAdd 0
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Distinct residue-class powers of the canonical niveau-one character are
distinct. -/
theorem cyclicNiveauOne_exactOrder (p f : Nat) (hp : 1 < p) (hf : 0 < f) :
    Function.Injective (fun e : ZMod (p ^ f - 1) ↦ cyclicNiveauOneBase p f ^ e.val) := by
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp
  letI : NeZero (p ^ f - 1) := ⟨by omega⟩
  intro e e' heq
  apply powerIndex_injective_of_orderOf_eq
      (Multiplicative.ofAdd
        ((p ^ f + 1 : Nat) : ZMod (p ^ (2 * f) - 1)))
      (cyclicNiveauOneGeneratorOrder p f hp hf)
  simpa [cyclicNiveauOneBase] using
    DFunLike.congr_fun heq
      (Multiplicative.ofAdd (1 : ZMod (p ^ (2 * f) - 1)))

/-- Distinct residue-class powers of the canonical niveau-two character are
distinct. -/
theorem cyclicNiveauTwo_exactOrder (p f : Nat) (hp : 1 < p) (hf : 0 < f) :
    Function.Injective
      (fun e : ZMod (p ^ (2 * f) - 1) ↦ cyclicNiveauTwoBase p f ^ e.val) := by
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp
  have hfactor := fundamentalCharacterOrderFactorization p f
  letI : NeZero (p ^ (2 * f) - 1) :=
    ⟨by rw [hfactor]; exact Nat.mul_ne_zero (by omega) (by omega)⟩
  intro e e' heq
  apply powerIndex_injective_of_orderOf_eq
      (Multiplicative.ofAdd (1 : ZMod (p ^ (2 * f) - 1)))
      (cyclicNiveauTwoGeneratorOrder p f)
  simpa [cyclicNiveauTwoBase] using
    DFunLike.congr_fun heq
      (Multiplicative.ofAdd (1 : ZMod (p ^ (2 * f) - 1)))

/-- The canonical niveau-two base has norm equal to the niveau-one base. -/
theorem cyclicNiveauTwo_norm (p f : Nat)
    (g : Multiplicative (ZMod (p ^ (2 * f) - 1))) :
    (cyclicNiveauTwoBase p f g) ^ (p ^ f + 1) = cyclicNiveauOneBase p f g := by
  change Multiplicative.ofAdd ((p ^ f + 1) • g.toAdd) =
    Multiplicative.ofAdd
      (((p ^ f + 1 : Nat) : ZMod (p ^ (2 * f) - 1)) * g.toAdd)
  rw [nsmul_eq_mul]

/-- A concrete finite cyclic realization of the two systems of fundamental
characters, with the exact periods and normalization used in the manuscript. -/
def cyclicFundamentalCharacterSystem (p f : Nat) (hp : 1 < p) (hf : 0 < f) :
    FundamentalCharacterSystem p f
      (Multiplicative (ZMod (p ^ (2 * f) - 1)))
      (Multiplicative (ZMod (p ^ (2 * f) - 1))) where
  niveauOneBase := cyclicNiveauOneBase p f
  niveauTwoBase := cyclicNiveauTwoBase p f
  niveauOne_period := cyclicNiveauOne_period p f
  niveauTwo_period := cyclicNiveauTwo_period p f
  niveauOne_exactOrder := cyclicNiveauOne_exactOrder p f hp hf
  niveauTwo_exactOrder := cyclicNiveauTwo_exactOrder p f hp hf
  niveauTwo_norm := cyclicNiveauTwo_norm p f

/-- An ordered pair of multiplicative characters. -/
structure OrderedCharacterPair (I A : Type*) [Monoid I] [CommGroup A] where
  left : I →* A
  right : I →* A

/-- An ordered character pair is scalar when its two characters agree. -/
def OrderedCharacterPair.IsScalar {I A : Type*} [Monoid I] [CommGroup A]
    (rho : OrderedCharacterPair I A) : Prop :=
  rho.left = rho.right

/-- The exponent of the niveau-one fundamental character `omega_i` relative to
`omega_0`, in the cyclic character group of order `p ^ f - 1`. -/
def niveauOneFundamentalExponent (p f : Nat) (hf : 2 ≤ f) (i : ZMod f) :
    ZMod (p ^ f - 1) :=
  inversePower p f hf i

/-- The exponent of the niveau-two fundamental character `omega'_i` relative
to `omega'_0`, in the cyclic character group of order `p ^ (2 * f) - 1`. -/
def niveauTwoFundamentalExponent (p f : Nat) (hf : 2 ≤ f) (i : ZMod (2 * f)) :
    ZMod (p ^ (2 * f) - 1) :=
  inversePower p (2 * f) (by omega) i

/-- The niveau-one fundamental exponents satisfy the manuscript's Frobenius recurrence. -/
theorem niveauOneFundamentalExponent_succ (p f : Nat) (hp : 1 ≤ p) (hf : 2 ≤ f)
    (i : ZMod f) :
    (p : ZMod (p ^ f - 1)) * niveauOneFundamentalExponent p f hf (i + 1) =
      niveauOneFundamentalExponent p f hf i := by
  exact inversePower_succ p f hp hf i

/-- The niveau-two fundamental exponents satisfy the manuscript's Frobenius recurrence. -/
theorem niveauTwoFundamentalExponent_succ (p f : Nat) (hp : 1 ≤ p) (hf : 2 ≤ f)
    (i : ZMod (2 * f)) :
    (p : ZMod (p ^ (2 * f) - 1)) * niveauTwoFundamentalExponent p f hf (i + 1) =
      niveauTwoFundamentalExponent p f hf i := by
  exact inversePower_succ p (2 * f) hp (by omega) i

/-- The exact-order additive character sending a niveau-one residue-class
exponent to the corresponding power of `omega_0`. -/
noncomputable def niveauOneExponentCharacter {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    AddChar (ZMod (p ^ f - 1)) (I →* A) := by
  letI : NeZero (p ^ f - 1) := ⟨by
    have : 1 < p ^ f := one_lt_pow₀ (by omega) (by omega)
    omega⟩
  refine
    { toFun := fun e ↦ chars.niveauOneBase ^ e.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := ?_ }
  intro e e'
  ext g
  simp only [ZMod.val_add, MonoidHom.pow_apply, MonoidHom.mul_apply]
  rw [← pow_eq_pow_mod (e.val + e'.val) (chars.niveauOne_period g), pow_add]

/-- The exact-order additive character sending a niveau-two residue-class
exponent to the corresponding power of `omega'_0`. -/
noncomputable def niveauTwoExponentCharacter {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    AddChar (ZMod (p ^ (2 * f) - 1)) (I →* A) := by
  letI : NeZero (p ^ (2 * f) - 1) := ⟨by
    have : 1 < p ^ (2 * f) := one_lt_pow₀ (by omega) (by omega)
    omega⟩
  refine
    { toFun := fun e ↦ chars.niveauTwoBase ^ e.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := ?_ }
  intro e e'
  ext g
  simp only [ZMod.val_add, MonoidHom.pow_apply, MonoidHom.mul_apply]
  rw [← pow_eq_pow_mod (e.val + e'.val) (chars.niveauTwo_period g), pow_add]

/-- The indexed niveau-one fundamental character represented relative to
`omega_0`. -/
noncomputable def FundamentalCharacterSystem.niveauOne {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (chars : FundamentalCharacterSystem p f I A)
    (hp : 2 ≤ p) (hf : 2 ≤ f) (i : ZMod f) : I →* A :=
  niveauOneExponentCharacter hp hf chars (niveauOneFundamentalExponent p f hf i)

/-- The indexed niveau-two fundamental character represented relative to
`omega'_0`. -/
noncomputable def FundamentalCharacterSystem.niveauTwo {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (chars : FundamentalCharacterSystem p f I A)
    (hp : 2 ≤ p) (hf : 2 ≤ f) (i : ZMod (2 * f)) : I →* A :=
  niveauTwoExponentCharacter hp hf chars (niveauTwoFundamentalExponent p f hf i)

/-- The derived niveau-one fundamental characters satisfy the manuscript's
Frobenius recurrence. -/
theorem FundamentalCharacterSystem.niveauOne_frobenius {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A]
    (chars : FundamentalCharacterSystem p f I A) (hp : 2 ≤ p) (hf : 2 ≤ f)
    (i : ZMod f) :
    (chars.niveauOne hp hf (i + 1)) ^ p = chars.niveauOne hp hf i := by
  change (niveauOneExponentCharacter hp hf chars
      (niveauOneFundamentalExponent p f hf (i + 1))) ^ p =
    niveauOneExponentCharacter hp hf chars
      (niveauOneFundamentalExponent p f hf i)
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simpa [nsmul_eq_mul] using niveauOneFundamentalExponent_succ p f (by omega) hf i

/-- The derived niveau-two fundamental characters satisfy the manuscript's
Frobenius recurrence. -/
theorem FundamentalCharacterSystem.niveauTwo_frobenius {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A]
    (chars : FundamentalCharacterSystem p f I A) (hp : 2 ≤ p) (hf : 2 ≤ f)
    (i : ZMod (2 * f)) :
    (chars.niveauTwo hp hf (i + 1)) ^ p = chars.niveauTwo hp hf i := by
  change (niveauTwoExponentCharacter hp hf chars
      (niveauTwoFundamentalExponent p f hf (i + 1))) ^ p =
    niveauTwoExponentCharacter hp hf chars
      (niveauTwoFundamentalExponent p f hf i)
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simpa [nsmul_eq_mul] using niveauTwoFundamentalExponent_succ p f (by omega) hf i

/-- Periodic extension of an index from `ZMod (2 * f)` to `ZMod f`. -/
def periodicIndex {f : Nat} (_hf : 2 ≤ f) (i : ZMod (2 * f)) : ZMod f := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  exact (i.val : ZMod f)

/-- On representatives in the first half of the doubled cycle, periodic
reduction is the evident index. -/
theorem periodicIndex_natCast {f : Nat} (hf : 2 ≤ f) (j : Nat) (hj : j < f) :
    periodicIndex hf (j : ZMod (2 * f)) = (j : ZMod f) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  simp [periodicIndex, ZMod.val_natCast_of_lt (by omega : j < 2 * f)]

/-- Moving an integer representative into the second half of the doubled
cycle does not change its periodic reduction. -/
theorem periodicIndex_add_natCast {f : Nat} (hf : 2 ≤ f) (j : Nat) :
    periodicIndex hf ((f + j : Nat) : ZMod (2 * f)) = (j : ZMod f) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  simp [periodicIndex]

/-- Periodic reduction is the canonical ring homomorphism from the doubled
cycle to the original cycle. -/
theorem periodicIndex_eq_castHom {f : Nat} (hf : 2 ≤ f) (i : ZMod (2 * f)) :
    periodicIndex hf i =
      ZMod.castHom (show f ∣ 2 * f by exact ⟨2, by omega⟩) (ZMod f) i := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val i]
  simp [periodicIndex]

/-- Periodic reduction commutes with the predecessor operation used in the
carry recurrence. -/
theorem periodicIndex_sub_one {f : Nat} (hf : 2 ≤ f) (i : ZMod (2 * f)) :
    periodicIndex hf (i - 1) = periodicIndex hf i - 1 := by
  rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
  simp

/-- Periodic extension of phantom coordinates from `ZMod f` to `ZMod (2 * f)`. -/
def PhantomWeight.periodicU {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (i : ZMod (2 * f)) : Nat :=
  sigma.u (periodicIndex hf i)

/-- The well-defined lift `t ↦ (p ^ f + 1) * t` from exponents modulo
`p ^ f - 1` to exponents modulo `p ^ (2 * f) - 1`. -/
def liftQPlusOne (p f : Nat) (t : ZMod (p ^ f - 1)) : ZMod (p ^ (2 * f) - 1) :=
  ((p ^ f + 1) * t.val : Nat)

/-- The two residue-class exponents determining an ordered pair of niveau-one
or niveau-two fundamental characters. -/
inductive OrderedCharacterExponents (p f : Nat) where
  | niveauOne (left right : ZMod (p ^ f - 1))
  | niveauTwo (left right : ZMod (p ^ (2 * f) - 1))

/-- The contribution from a niveau-one subset of indices. -/
noncomputable def niveauOneProfileSum {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) : ZMod (p ^ f - 1) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  exact (Finset.univ.filter (fun i ↦ i ∈ J)).sum fun i ↦
    (sigma.u i : ZMod (p ^ f - 1)) * niveauOneFundamentalExponent p f hf i

/-- The contribution from a niveau-two subset, using the periodic extension of `u_i`. -/
noncomputable def niveauTwoProfileSum {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f))) :
    ZMod (p ^ (2 * f) - 1) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  exact (Finset.univ.filter (fun i ↦ i ∈ J)).sum fun i ↦
    (sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
      niveauTwoFundamentalExponent p f hf i

/-- The product of the niveau-one fundamental characters selected by a subset. -/
noncomputable def niveauOneCharacterProduct {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (J : Set (ZMod f)) : I →* A := by
  letI : NeZero f := ⟨by omega⟩
  classical
  exact (Finset.univ.filter (fun i ↦ i ∈ J)).prod fun i ↦
    (chars.niveauOne hp hf i) ^ sigma.u i

/-- The product of the niveau-two fundamental characters selected by a subset. -/
noncomputable def niveauTwoCharacterProduct {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (J : Set (ZMod (2 * f))) : I →* A := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  exact (Finset.univ.filter (fun i ↦ i ∈ J)).prod fun i ↦
    (chars.niveauTwo hp hf i) ^ sigma.periodicU hf i

/-- The ordered pair of actual characters attached to a phantom weight and profile. -/
noncomputable def profileCharacterPair {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f) :
    Profile f → OrderedCharacterPair I A
  | .niveauOne J =>
      { left := chars.niveauOneBase ^ sigma.t.val *
          niveauOneCharacterProduct hp hf chars sigma J
        right := chars.niveauOneBase ^ sigma.t.val *
          niveauOneCharacterProduct hp hf chars sigma Jᶜ }
  | .niveauTwo J _ =>
      { left := chars.niveauTwoBase ^ ((p ^ f + 1) * sigma.t.val) *
          niveauTwoCharacterProduct hp hf chars sigma J
        right := chars.niveauTwoBase ^ ((p ^ f + 1) * sigma.t.val) *
          niveauTwoCharacterProduct hp hf chars sigma Jᶜ }

/-- The ordered character exponents attached to a phantom weight and a profile. -/
noncomputable def profileCharacterExponents {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : Profile f → OrderedCharacterExponents p f
  | .niveauOne J => .niveauOne
      (sigma.t + niveauOneProfileSum hf sigma J)
      (sigma.t + niveauOneProfileSum hf sigma Jᶜ)
  | .niveauTwo J _ => .niveauTwo
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J)
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ)

/-- Realize an ordered exponent pair as an ordered pair of actual characters. -/
noncomputable def realizeOrderedCharacterExponents {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    OrderedCharacterExponents p f → OrderedCharacterPair I A
  | .niveauOne left right =>
      { left := niveauOneExponentCharacter hp hf chars left
        right := niveauOneExponentCharacter hp hf chars right }
  | .niveauTwo left right =>
      { left := niveauTwoExponentCharacter hp hf chars left
        right := niveauTwoExponentCharacter hp hf chars right }

/-- The selected niveau-one character product is the character represented by
the selected exponent sum. -/
theorem niveauOneCharacterProduct_eq_exponentCharacter {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (J : Set (ZMod f)) :
    niveauOneCharacterProduct hp hf chars sigma J =
      niveauOneExponentCharacter hp hf chars (niveauOneProfileSum hf sigma J) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  let s := Finset.univ.filter (fun i ↦ i ∈ J)
  change s.prod (fun i ↦
      (niveauOneExponentCharacter hp hf chars
        (niveauOneFundamentalExponent p f hf i)) ^ sigma.u i) =
    niveauOneExponentCharacter hp hf chars
      (s.sum fun i ↦ (sigma.u i : ZMod (p ^ f - 1)) *
        niveauOneFundamentalExponent p f hf i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        AddChar.map_add_eq_mul, ih]
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      simp [nsmul_eq_mul]

/-- The selected niveau-two character product is the character represented by
the selected exponent sum. -/
theorem niveauTwoCharacterProduct_eq_exponentCharacter {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (J : Set (ZMod (2 * f))) :
    niveauTwoCharacterProduct hp hf chars sigma J =
      niveauTwoExponentCharacter hp hf chars (niveauTwoProfileSum hf sigma J) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  let s := Finset.univ.filter (fun i ↦ i ∈ J)
  change s.prod (fun i ↦
      (niveauTwoExponentCharacter hp hf chars
        (niveauTwoFundamentalExponent p f hf i)) ^ sigma.periodicU hf i) =
    niveauTwoExponentCharacter hp hf chars
      (s.sum fun i ↦ (sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
        niveauTwoFundamentalExponent p f hf i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        AddChar.map_add_eq_mul, ih]
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      simp [nsmul_eq_mul]

/-- The lifted determinant exponent realizes as the displayed `(q + 1)`st
power of the niveau-two base character. -/
theorem niveauTwoExponentCharacter_liftQPlusOne {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (t : ZMod (p ^ f - 1)) :
    niveauTwoExponentCharacter hp hf chars (liftQPlusOne p f t) =
      chars.niveauTwoBase ^ ((p ^ f + 1) * t.val) := by
  letI : NeZero (p ^ (2 * f) - 1) := ⟨by
    have : 1 < p ^ (2 * f) := one_lt_pow₀ (by omega) (by omega)
    omega⟩
  ext g
  change (chars.niveauTwoBase g) ^ (liftQPlusOne p f t).val =
    (chars.niveauTwoBase g) ^ ((p ^ f + 1) * t.val)
  rw [liftQPlusOne, ZMod.val_natCast]
  exact (pow_eq_pow_mod ((p ^ f + 1) * t.val) (chars.niveauTwo_period g)).symm

/-- A niveau-one exponent character is the niveau-two exponent character of
its canonical `(q + 1)`-multiple. -/
theorem niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (t : ZMod (p ^ f - 1)) :
    niveauOneExponentCharacter hp hf chars t =
      niveauTwoExponentCharacter hp hf chars (liftQPlusOne p f t) := by
  rw [niveauTwoExponentCharacter_liftQPlusOne]
  ext g
  change (chars.niveauOneBase g) ^ t.val =
    (chars.niveauTwoBase g) ^ ((p ^ f + 1) * t.val)
  rw [pow_mul, chars.niveauTwo_norm]

/-- The actual ordered character-pair formula is represented by the ordered
residue-class exponent formula. -/
theorem profileCharacterPair_eq_realize_exponents {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (J : Profile f) :
    profileCharacterPair hp hf chars sigma J =
      realizeOrderedCharacterExponents hp hf chars
        (profileCharacterExponents hf sigma J) := by
  cases J with
  | niveauOne J =>
      simp only [profileCharacterPair, profileCharacterExponents,
        realizeOrderedCharacterExponents]
      congr 1
      · change chars.niveauOneBase ^ sigma.t.val *
            niveauOneCharacterProduct hp hf chars sigma J =
          niveauOneExponentCharacter hp hf chars
            (sigma.t + niveauOneProfileSum hf sigma J)
        rw [niveauOneCharacterProduct_eq_exponentCharacter,
          AddChar.map_add_eq_mul]
        rfl
      · change chars.niveauOneBase ^ sigma.t.val *
            niveauOneCharacterProduct hp hf chars sigma Jᶜ =
          niveauOneExponentCharacter hp hf chars
            (sigma.t + niveauOneProfileSum hf sigma Jᶜ)
        rw [niveauOneCharacterProduct_eq_exponentCharacter,
          AddChar.map_add_eq_mul]
        rfl
  | niveauTwo J hJ =>
      simp only [profileCharacterPair, profileCharacterExponents,
        realizeOrderedCharacterExponents]
      congr 1
      · change chars.niveauTwoBase ^ ((p ^ f + 1) * sigma.t.val) *
            niveauTwoCharacterProduct hp hf chars sigma J =
          niveauTwoExponentCharacter hp hf chars
            (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J)
        rw [niveauTwoCharacterProduct_eq_exponentCharacter,
          AddChar.map_add_eq_mul, niveauTwoExponentCharacter_liftQPlusOne]
      · change chars.niveauTwoBase ^ ((p ^ f + 1) * sigma.t.val) *
            niveauTwoCharacterProduct hp hf chars sigma Jᶜ =
          niveauTwoExponentCharacter hp hf chars
            (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ)
        rw [niveauTwoCharacterProduct_eq_exponentCharacter,
          AddChar.map_add_eq_mul, niveauTwoExponentCharacter_liftQPlusOne]

/-- For an exact fundamental-character system, equality of actual ordered
niveau-one character pairs implies equality of their ordered exponents. -/
theorem niveauOneProfileCharacterExponents_eq_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J')) :
    profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J') := by
  have hreal :
      realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma (.niveauOne J)) =
        realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma' (.niveauOne J')) := by
    rw [← profileCharacterPair_eq_realize_exponents hp hf chars sigma (.niveauOne J),
      ← profileCharacterPair_eq_realize_exponents hp hf chars sigma' (.niveauOne J')]
    exact h
  apply congrArg₂ OrderedCharacterExponents.niveauOne
  · apply chars.niveauOneExactOrder
    exact congrArg OrderedCharacterPair.left hreal
  · apply chars.niveauOneExactOrder
    exact congrArg OrderedCharacterPair.right hreal

/-- For an exact fundamental-character system, equality of actual ordered
niveau-two character pairs implies equality of their ordered exponents. -/
theorem niveauTwoProfileCharacterExponents_eq_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ')) :
    profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ') := by
  have hreal :
      realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma (.niveauTwo J hJ)) =
        realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma' (.niveauTwo J' hJ')) := by
    rw [← profileCharacterPair_eq_realize_exponents hp hf chars sigma (.niveauTwo J hJ),
      ← profileCharacterPair_eq_realize_exponents hp hf chars sigma' (.niveauTwo J' hJ')]
    exact h
  apply congrArg₂ OrderedCharacterExponents.niveauTwo
  · apply chars.niveauTwo_exactOrder
    exact congrArg OrderedCharacterPair.left hreal
  · apply chars.niveauTwo_exactOrder
    exact congrArg OrderedCharacterPair.right hreal

/-- Equality between a niveau-one profile pair and a niveau-two profile pair
identifies the canonical `(q + 1)`-lifts of both niveau-one exponents with the
corresponding niveau-two exponents. -/
theorem crossNiveauProfileCharacterExponents_eq_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Set (ZMod f))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (h : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K hK)) :
    liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma J) =
        liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K ∧
      liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
        liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' Kᶜ := by
  have hreal :
      realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma (.niveauOne J)) =
        realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma' (.niveauTwo K hK)) := by
    rw [← profileCharacterPair_eq_realize_exponents hp hf chars sigma (.niveauOne J),
      ← profileCharacterPair_eq_realize_exponents hp hf chars sigma' (.niveauTwo K hK)]
    exact h
  constructor
  · apply chars.niveauTwo_exactOrder
    have hleft := congrArg OrderedCharacterPair.left hreal
    change niveauOneExponentCharacter hp hf chars
        (sigma.t + niveauOneProfileSum hf sigma J) =
      niveauTwoExponentCharacter hp hf chars
        (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K) at hleft
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne] at hleft
    exact hleft
  · apply chars.niveauTwo_exactOrder
    have hright := congrArg OrderedCharacterPair.right hreal
    change niveauOneExponentCharacter hp hf chars
        (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
      niveauTwoExponentCharacter hp hf chars
        (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' Kᶜ) at hright
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne] at hright
    exact hright

/-- Iterating the Frobenius recurrence shifts a niveau-two fundamental
exponent by an arbitrary natural number. -/
theorem niveauTwoFundamentalExponent_add_nat (p f : Nat) (hp : 1 ≤ p)
    (hf : 2 ≤ f) (i : ZMod (2 * f)) (n : Nat) :
    (p : ZMod (p ^ (2 * f) - 1)) ^ n *
        niveauTwoFundamentalExponent p f hf (i + (n : ZMod (2 * f))) =
      niveauTwoFundamentalExponent p f hf i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hindex :
          i + ((n + 1 : Nat) : ZMod (2 * f)) =
            (i + (n : ZMod (2 * f))) + 1 := by
        push_cast
        ring
      rw [hindex, pow_succ]
      calc
        (p : ZMod (p ^ (2 * f) - 1)) ^ n * p *
              niveauTwoFundamentalExponent p f hf
                (i + (n : ZMod (2 * f)) + 1) =
            (p : ZMod (p ^ (2 * f) - 1)) ^ n *
              ((p : ZMod (p ^ (2 * f) - 1)) *
                niveauTwoFundamentalExponent p f hf
                  (i + (n : ZMod (2 * f)) + 1)) := by ring
        _ = (p : ZMod (p ^ (2 * f) - 1)) ^ n *
              niveauTwoFundamentalExponent p f hf
                (i + (n : ZMod (2 * f))) := by
              rw [niveauTwoFundamentalExponent_succ p f hp hf]
        _ = niveauTwoFundamentalExponent p f hf i := ih

/-- Reduction from the doubled cyclic index modulo the half-period is
unchanged by adding that half-period. -/
theorem periodicIndex_add_half {f : Nat} (hf : 2 ≤ f)
    (i : ZMod (2 * f)) : periodicIndex hf (i + f) = periodicIndex hf i := by
  rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
  simp

/-- Multiplication by `p ^ f` takes the complementary niveau-two profile sum
to the selected profile sum. -/
theorem niveauTwoProfileSum_mul_power_eq_compl {p f : Nat}
    (hp : 1 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    (p : ZMod (p ^ (2 * f) - 1)) ^ f *
        niveauTwoProfileSum hf sigma Kᶜ =
      niveauTwoProfileSum hf sigma K := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  let e : Equiv.Perm (ZMod (2 * f)) := Equiv.addRight (f : ZMod (2 * f))
  rw [niveauTwoProfileSum, niveauTwoProfileSum, Finset.mul_sum]
  symm
  apply Finset.sum_equiv e
  · intro i
    simpa [e] using hK i
  · intro i hi
    change
      (sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf i =
        (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          ((sigma.periodicU hf (i + f) : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (i + f))
    have hperiodic : sigma.periodicU hf (i + f) = sigma.periodicU hf i := by
      simp only [PhantomWeight.periodicU]
      rw [periodicIndex_add_half hf]
    rw [hperiodic]
    have hexp := niveauTwoFundamentalExponent_add_nat p f hp hf i f
    calc
      (sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf i =
          (sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
            ((p : ZMod (p ^ (2 * f) - 1)) ^ f *
              niveauTwoFundamentalExponent p f hf (i + f)) := by rw [hexp]
      _ = (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          ((sigma.periodicU hf i : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (i + f)) := by ring

/-- A canonical niveau-one exponent lift is fixed by multiplication by
`p ^ f` in the doubled exponent ring. -/
theorem power_mul_liftQPlusOne {p f : Nat} (hp : 2 ≤ p) (_hf : 1 ≤ f)
    (t : ZMod (p ^ f - 1)) :
    (p : ZMod (p ^ (2 * f) - 1)) ^ f * liftQPlusOne p f t =
      liftQPlusOne p f t := by
  letI : NeZero (p ^ (2 * f) - 1) := ⟨by
    have : 1 < p ^ (2 * f) := one_lt_pow₀ (by omega) (by omega)
    omega⟩
  have hpower : (p : ZMod (p ^ (2 * f) - 1)) ^ (2 * f) = 1 := by
    rw [← Nat.cast_pow]
    have hone : 1 ≤ p ^ (2 * f) := one_le_pow₀ (by omega)
    have hnat : p ^ (2 * f) = (p ^ (2 * f) - 1) + 1 :=
      (Nat.sub_add_cancel hone).symm
    calc
      ((p ^ (2 * f) : Nat) : ZMod (p ^ (2 * f) - 1)) =
          ((p ^ (2 * f) - 1) + 1 : Nat) :=
        congrArg (fun n : Nat ↦ (n : ZMod (p ^ (2 * f) - 1))) hnat
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hsquare :
      (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          (p : ZMod (p ^ (2 * f) - 1)) ^ f = 1 := by
    rw [← pow_add, show f + f = 2 * f by omega, hpower]
  simp only [liftQPlusOne, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow]
  calc
    (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          (((p : ZMod (p ^ (2 * f) - 1)) ^ f + 1) * t.val) =
        (((p : ZMod (p ^ (2 * f) - 1)) ^ f *
            (p : ZMod (p ^ (2 * f) - 1)) ^ f) +
          (p : ZMod (p ^ (2 * f) - 1)) ^ f) * t.val := by ring
    _ = (1 + (p : ZMod (p ^ (2 * f) - 1)) ^ f) * t.val := by rw [hsquare]
    _ = ((p : ZMod (p ^ (2 * f) - 1)) ^ f + 1) * t.val := by ring

/-- Equality between a niveau-one and a niveau-two profile pair forces the
niveau-one pair to be scalar. -/
theorem crossNiveauProfileCharacterPair_isScalar {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Set (ZMod f))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hpair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K hK)) :
    (profileCharacterPair hp hf chars sigma (.niveauOne J)).IsScalar := by
  rcases crossNiveauProfileCharacterExponents_eq_of_pair_eq hp hf chars
    sigma sigma' J K hK hpair with ⟨hleft, hright⟩
  let q : ZMod (p ^ (2 * f) - 1) := (p : ZMod (p ^ (2 * f) - 1)) ^ f
  have ht : q * liftQPlusOne p f sigma'.t = liftQPlusOne p f sigma'.t :=
    power_mul_liftQPlusOne (by omega) (by omega) sigma'.t
  have hsourceRight :
      q * liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
        liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma Jᶜ) :=
    power_mul_liftQPlusOne (by omega) (by omega) _
  have hsum : q * niveauTwoProfileSum hf sigma' Kᶜ =
      niveauTwoProfileSum hf sigma' K :=
    niveauTwoProfileSum_mul_power_eq_compl (by omega) hf sigma' K hK
  have hrel :
      q * (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' Kᶜ) =
        liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K := by
    rw [mul_add, ht, hsum]
  have hexp :
      liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma J) =
        liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := by
    calc
      liftQPlusOne p f (sigma.t + niveauOneProfileSum hf sigma J) =
          liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K := hleft
      _ = q * (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' Kᶜ) :=
        hrel.symm
      _ = q * liftQPlusOne p f
          (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := by rw [hright]
      _ = liftQPlusOne p f
          (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := hsourceRight
  have hbase :
      sigma.t + niveauOneProfileSum hf sigma J =
        sigma.t + niveauOneProfileSum hf sigma Jᶜ := by
    have hchar : niveauOneExponentCharacter hp hf chars
          (sigma.t + niveauOneProfileSum hf sigma J) =
        niveauOneExponentCharacter hp hf chars
          (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := by
      rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne,
        niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne, hexp]
    apply chars.niveauOneExactOrder
    exact hchar
  rw [profileCharacterPair_eq_realize_exponents]
  change niveauOneExponentCharacter hp hf chars
      (sigma.t + niveauOneProfileSum hf sigma J) =
    niveauOneExponentCharacter hp hf chars
      (sigma.t + niveauOneProfileSum hf sigma Jᶜ)
  rw [hbase]

/-- Thus an equality between opposite-niveau profile pairs makes both ordered
character pairs scalar. -/
-- KLSposet.crossNiveauProfileCharacterPair_eq_implies_scalar formalizes \label{rem:same-f} in poset.tex.
theorem crossNiveauProfileCharacterPair_eq_implies_scalar {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Set (ZMod f))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hpair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K hK)) :
    (profileCharacterPair hp hf chars sigma (.niveauOne J)).IsScalar ∧
      (profileCharacterPair hp hf chars sigma' (.niveauTwo K hK)).IsScalar := by
  have hscalar := crossNiveauProfileCharacterPair_isScalar hp hf chars
    sigma sigma' J K hK hpair
  exact ⟨hscalar, by simpa only [hpair] using hscalar⟩

end KLSposet
