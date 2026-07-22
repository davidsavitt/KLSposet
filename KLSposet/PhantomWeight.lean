import KLSposet.Hodge

set_option autoImplicit false

namespace KLSposet

/-- The element denoted `p⁻ⁱ` in `ZMod (p ^ f - 1)`, using the representative
`0 ≤ i.val < f` and the identity `p ^ f = 1` in that ring. -/
def inversePower (p f : Nat) (_hf : 2 ≤ f) (i : ZMod f) : ZMod (p ^ f - 1) := by
  letI : NeZero f := ⟨by omega⟩
  exact (p : ZMod (p ^ f - 1)) ^ (f - i.val)

/-- Multiplication by `p` shifts the cyclic inverse-power index backwards. -/
theorem inversePower_succ (p f : Nat) (hp : 1 ≤ p) (hf : 2 ≤ f) (j : ZMod f) :
    (p : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) =
      inversePower p f hf j := by
  letI : NeZero f := ⟨by omega⟩
  have hpow : (p : ZMod (p ^ f - 1)) ^ f = 1 := by
    rw [← Nat.cast_pow]
    have hone : 1 ≤ p ^ f := one_le_pow₀ hp
    have hnat : p ^ f = (p ^ f - 1) + 1 := (Nat.sub_add_cancel hone).symm
    calc
      ((p ^ f : Nat) : ZMod (p ^ f - 1)) = ((p ^ f - 1) + 1 : Nat) :=
        congrArg (fun n : Nat ↦ (n : ZMod (p ^ f - 1))) hnat
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  letI : Fact (1 < f) := ⟨by omega⟩
  have honeval : (1 : ZMod f).val = 1 := by
    rw [ZMod.val_one]
  by_cases hnowrap : j.val + 1 < f
  · have hval : (j + 1).val = j.val + 1 := by
      have hlt : j.val + (1 : ZMod f).val < f := by
        simpa only [honeval] using hnowrap
      simpa only [honeval] using ZMod.val_add_of_lt (a := j) (b := 1) hlt
    rw [inversePower, inversePower, hval, ← pow_succ']
    congr 1
    omega
  · have hj : j.val + 1 = f := by
      have hjlt := j.val_lt
      omega
    have hval : (j + 1).val = 0 := by
      rw [ZMod.val_add, honeval, hj, Nat.mod_self]
    have hsub : f - j.val = 1 := by omega
    rw [inversePower, inversePower, hval, hsub]
    simp only [Nat.sub_zero, pow_one, hpow, mul_one]

/-- The inverse power at the zero index is one. -/
theorem inversePower_zero (p f : Nat) (hp : 1 ≤ p) (hf : 2 ≤ f) :
    inversePower p f hf 0 = 1 := by
  letI : NeZero f := ⟨by omega⟩
  have hpow : (p : ZMod (p ^ f - 1)) ^ f = 1 := by
    rw [← Nat.cast_pow]
    have hone : 1 ≤ p ^ f := one_le_pow₀ hp
    have hnat : p ^ f = (p ^ f - 1) + 1 := (Nat.sub_add_cancel hone).symm
    calc
      ((p ^ f : Nat) : ZMod (p ^ f - 1)) = ((p ^ f - 1) + 1 : Nat) :=
        congrArg (fun n : Nat ↦ (n : ZMod (p ^ f - 1))) hnat
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  simpa [inversePower] using hpow

/-- The weighted residue class `∑ i, p⁻ⁱ shift i` modulo `p ^ f - 1`. -/
def translationExponent (p f : Nat) (hf : 2 ≤ f) (shift : ZMod f → Int) :
    ZMod (p ^ f - 1) := by
  letI : NeZero f := ⟨by omega⟩
  exact ∑ i, (shift i : ZMod (p ^ f - 1)) * inversePower p f hf i

/-- The weighted exponent is additive in the translation vector. -/
theorem translationExponent_add (p f : Nat) (hf : 2 ≤ f) (a b : ZMod f → Int) :
    translationExponent p f hf (a + b) =
      translationExponent p f hf a + translationExponent p f hf b := by
  simp [translationExponent, add_mul, Finset.sum_add_distrib]

/-- The weighted exponent negates with the translation vector. -/
theorem translationExponent_neg (p f : Nat) (hf : 2 ≤ f) (a : ZMod f → Int) :
    translationExponent p f hf (-a) = -translationExponent p f hf a := by
  simp [translationExponent]

/-- The translation lattice `Λ` from the manuscript. -/
def TranslationLattice (p f : Nat) (hf : 2 ≤ f) : AddSubgroup (ZMod f → Int) where
  carrier := {shift | translationExponent p f hf shift = 0}
  zero_mem' := by simp [translationExponent]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    change translationExponent p f hf (a + b) = 0
    rw [translationExponent_add]
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    change translationExponent p f hf (-a) = 0
    rw [translationExponent_neg]
    rw [ha, neg_zero]

namespace HodgeType

/-- A Hodge type is determined by its two coordinate functions. -/
@[ext]
theorem ext {f : Nat} {r s : HodgeType f} (hupper : r.upper = s.upper)
    (hlower : r.lower = s.lower) : r = s := by
  cases r
  cases s
  simp_all

end HodgeType

namespace PBoundedHodgeType

/-- Translation preserves all gaps and hence preserves `p`-boundedness. -/
def translate {p f : Nat} (r : PBoundedHodgeType p f) (shift : ZMod f → Int) :
    PBoundedHodgeType p f :=
  ⟨r.1.translate shift, by
    intro i
    change (r.1.upper i + shift i) - (r.1.lower i + shift i) ≤ (p : Int)
    have hbound := r.2 i
    change r.1.upper i - r.1.lower i ≤ (p : Int) at hbound
    omega⟩

/-- Translation by the zero vector fixes a bounded Hodge type. -/
@[simp]
theorem translate_zero {p f : Nat} (r : PBoundedHodgeType p f) :
    r.translate 0 = r := by
  apply Subtype.ext
  apply HodgeType.ext <;> funext i <;> simp [translate, HodgeType.translate]

/-- Successive translations add their translation vectors. -/
theorem translate_add {p f : Nat} (r : PBoundedHodgeType p f) (a b : ZMod f → Int) :
    (r.translate a).translate b = r.translate (a + b) := by
  apply Subtype.ext
  apply HodgeType.ext <;> funext i <;>
    simp [translate, HodgeType.translate, add_assoc]

end PBoundedHodgeType

/-- Equivalence of bounded Hodge types under translation by the lattice `Λ`. -/
def TranslationEquivalent {p f : Nat} (hf : 2 ≤ f)
    (r s : PBoundedHodgeType p f) : Prop :=
  ∃ shift : ZMod f → Int, shift ∈ TranslationLattice p f hf ∧ s = r.translate shift

/-- The setoid of bounded Hodge types modulo translation by `Λ`. -/
def translationSetoid (p f : Nat) (hf : 2 ≤ f) : Setoid (PBoundedHodgeType p f) where
  r := TranslationEquivalent hf
  iseqv := {
    refl := by
      intro r
      exact ⟨0, (TranslationLattice p f hf).zero_mem, by simp⟩
    symm := by
      intro r s hrs
      rcases hrs with ⟨shift, hshift, rfl⟩
      refine ⟨-shift, (TranslationLattice p f hf).neg_mem hshift, ?_⟩
      rw [PBoundedHodgeType.translate_add]
      simp
    trans := by
      intro r s t hrs hst
      rcases hrs with ⟨a, ha, rfl⟩
      rcases hst with ⟨b, hb, rfl⟩
      refine ⟨a + b, (TranslationLattice p f hf).add_mem ha hb, ?_⟩
      exact PBoundedHodgeType.translate_add r a b }

/-- Equivalence classes of bounded Hodge types modulo translation by `Λ`. -/
def HodgeTranslationClass (p f : Nat) (hf : 2 ≤ f) :=
  Quotient (translationSetoid p f hf)

/-- The unrestricted tuple `(u_i; t)` associated to a Hodge type. -/
structure HodgeTuple (p f : Nat) where
  u : ZMod f → Nat
  t : ZMod (p ^ f - 1)

namespace HodgeType

/-- The tuple `(u_i; t)` associated to an arbitrary Hodge type. -/
def toTuple (p : Nat) {f : Nat} (hf : 2 ≤ f) (r : HodgeType f) : HodgeTuple p f where
  u i := (r.gap i).toNat
  t := translationExponent p f hf r.lower

end HodgeType

/-- A phantom Serre weight `(u_i; t)`, with every `u_i` in `[0, p]`. -/
structure PhantomWeight (p f : Nat) where
  u : ZMod f → Nat
  u_le : ∀ i, u i ≤ p
  t : ZMod (p ^ f - 1)

namespace PhantomWeight

/-- Phantom weights are determined by their coordinate function and determinant exponent. -/
@[ext]
theorem ext {p f : Nat} {sigma tau : PhantomWeight p f} (hu : sigma.u = tau.u)
    (ht : sigma.t = tau.t) : sigma = tau := by
  cases sigma
  cases tau
  simp_all

/-- A phantom weight with constant coordinate `u`. -/
def constantWeight (p f u : Nat) (hu : u ≤ p) (t : ZMod (p ^ f - 1)) :
    PhantomWeight p f where
  u _ := u
  u_le _ := hu
  t := t

/-- The constant scalar phantom weight `(ur; t)`. -/
def unramified (p f : Nat) (t : ZMod (p ^ f - 1)) : PhantomWeight p f :=
  constantWeight p f 0 (Nat.zero_le p) t

/-- The constant Barsotti--Tate phantom weight `(BT; t)`. -/
def barsottiTate (p f : Nat) (hp : 1 ≤ p) (t : ZMod (p ^ f - 1)) :
    PhantomWeight p f :=
  constantWeight p f 1 hp t

/-- The constant critical phantom weight `(crit; t)`. -/
def critical (p f : Nat) (t : ZMod (p ^ f - 1)) : PhantomWeight p f :=
  constantWeight p f (p - 1) (Nat.sub_le p 1) t

/-- The constant Steinberg phantom weight `(St; t)`. -/
def steinberg (p f : Nat) (t : ZMod (p ^ f - 1)) : PhantomWeight p f :=
  constantWeight p f p le_rfl t

/-- A canonical bounded Hodge-type representative of a phantom weight. -/
def toHodge {p f : Nat} (sigma : PhantomWeight p f) :
    PBoundedHodgeType p f := by
  let lower : ZMod f → Int := fun i ↦ if i = 0 then (sigma.t.val : Int) else 0
  let r : HodgeType f :=
    { upper := fun i ↦ lower i + (sigma.u i : Int)
      lower := lower
      ordered := by
        intro i
        exact le_add_of_nonneg_right (Int.natCast_nonneg (sigma.u i)) }
  refine ⟨r, ?_⟩
  intro i
  change (lower i + (sigma.u i : Int)) - lower i ≤ (p : Int)
  have hu : (sigma.u i : Int) ≤ (p : Int) := by exact_mod_cast sigma.u_le i
  omega

/-- The phantom Serre weight associated to a `p`-bounded Hodge type. -/
def ofHodge {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f) :
    PhantomWeight p f where
  u i := (r.1.gap i).toNat
  u_le i := by
    have hnonneg : 0 ≤ r.1.gap i := sub_nonneg.mpr (r.1.ordered i)
    have hbound := r.2 i
    have hcast : ((r.1.gap i).toNat : Int) = r.1.gap i :=
      Int.toNat_of_nonneg hnonneg
    have hbound' : ((r.1.gap i).toNat : Int) ≤ (p : Int) := by
      simpa only [hcast] using hbound
    exact_mod_cast hbound'
  t := translationExponent p f hf r.1.lower

/-- Encoding the canonical representative recovers the original phantom weight. -/
theorem ofHodge_toHodge {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : ofHodge hf sigma.toHodge = sigma := by
  have hpow : 1 < p ^ f := one_lt_pow₀ (by omega) (by omega)
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (p ^ f - 1) := ⟨by omega⟩
  apply PhantomWeight.ext
  · funext i
    simp [ofHodge, toHodge, HodgeType.gap]
  · change translationExponent p f hf
        (fun i ↦ if i = 0 then (sigma.t.val : Int) else 0) = sigma.t
    simp [translationExponent, inversePower_zero p f (by omega) hf]

/-- Translating by `Λ` does not change the associated phantom Serre weight. -/
theorem ofHodge_translate {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f)
    (shift : ZMod f → Int) (hshift : shift ∈ TranslationLattice p f hf) :
    ofHodge hf (r.translate shift) = ofHodge hf r := by
  apply PhantomWeight.ext
  · funext i
    simp [ofHodge, PBoundedHodgeType.translate, HodgeType.gap, HodgeType.translate]
  · change translationExponent p f hf (r.1.lower + shift) =
      translationExponent p f hf r.1.lower
    rw [translationExponent_add]
    change translationExponent p f hf shift = 0 at hshift
    rw [hshift, add_zero]

/-- Two bounded Hodge types have the same phantom encoding exactly when they differ by `Λ`. -/
theorem translationEquivalent_iff_ofHodge_eq {p f : Nat} (hf : 2 ≤ f)
    (r s : PBoundedHodgeType p f) :
    TranslationEquivalent hf r s ↔ ofHodge hf r = ofHodge hf s := by
  constructor
  · rintro ⟨shift, hshift, rfl⟩
    exact (ofHodge_translate hf r shift hshift).symm
  · intro h
    let shift : ZMod f → Int := fun i ↦ s.1.lower i - r.1.lower i
    have hgap : ∀ i, r.1.gap i = s.1.gap i := by
      intro i
      have hu := congrFun (congrArg PhantomWeight.u h) i
      change (r.1.gap i).toNat = (s.1.gap i).toNat at hu
      have hrnonneg : 0 ≤ r.1.gap i := sub_nonneg.mpr (r.1.ordered i)
      have hsnonneg : 0 ≤ s.1.gap i := sub_nonneg.mpr (s.1.ordered i)
      have hcast := congrArg (fun n : Nat ↦ (n : Int)) hu
      simpa only [Int.toNat_of_nonneg hrnonneg, Int.toNat_of_nonneg hsnonneg] using hcast
    have hshift : shift ∈ TranslationLattice p f hf := by
      change translationExponent p f hf shift = 0
      have hfun : shift = s.1.lower + (-r.1.lower) := by
        funext i
        simp [shift, sub_eq_add_neg]
      rw [hfun, translationExponent_add, translationExponent_neg]
      have ht := congrArg PhantomWeight.t h
      change translationExponent p f hf r.1.lower =
        translationExponent p f hf s.1.lower at ht
      rw [← ht, add_neg_cancel]
    refine ⟨shift, hshift, ?_⟩
    apply Subtype.ext
    apply HodgeType.ext
    · funext i
      change s.1.upper i = r.1.upper i + shift i
      have hi := hgap i
      change r.1.upper i - r.1.lower i = s.1.upper i - s.1.lower i at hi
      simp only [shift]
      omega
    · funext i
      change s.1.lower i = r.1.lower i + shift i
      simp [shift]

/-- The phantom encoding, descended to translation classes. -/
def classToPhantom {p f : Nat} (hf : 2 ≤ f) :
    HodgeTranslationClass p f hf → PhantomWeight p f :=
  Quotient.lift (ofHodge hf) (by
    intro r s hrs
    exact (translationEquivalent_iff_ofHodge_eq hf r s).mp hrs)

/-- Bounded Hodge types modulo `Λ` are in bijection with phantom Serre weights. -/
def translationClassEquivPhantom {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) :
    HodgeTranslationClass p f hf ≃ PhantomWeight p f where
  toFun := classToPhantom hf
  invFun sigma := Quotient.mk (translationSetoid p f hf) sigma.toHodge
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro r
    apply Quotient.sound
    exact (translationEquivalent_iff_ofHodge_eq hf _ _).mpr
      (ofHodge_toHodge hp hf (ofHodge hf r))
  right_inv := ofHodge_toHodge hp hf

/-- The integer cast of an encoded coordinate is the corresponding Hodge gap. -/
theorem ofHodge_u_intCast {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f)
    (i : ZMod f) : ((ofHodge hf r).u i : Int) = r.1.gap i := by
  change ((r.1.gap i).toNat : Int) = r.1.gap i
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (r.1.ordered i))

/-- Validity of `mu_j` on phantom Serre weights. -/
def MuValid {p f : Nat} (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  0 < sigma.u j ∧ sigma.u (j + 1) = 0

/-- Validity of `theta_j` on phantom Serre weights. -/
def ThetaValid {p f : Nat} (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  sigma.u j < p ∧ sigma.u (j + 1) = 0

/-- Validity of `nu_j` on phantom Serre weights. -/
def NuValid {p f : Nat} (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  sigma.u j = 0

/-- Hodge validity for `mu_j` is exactly phantom-coordinate validity. -/
theorem muValid_iff_ofHodge {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f)
    (j : ZMod f) : r.MuValid j ↔ (ofHodge hf r).MuValid j := by
  have hj := ofHodge_u_intCast hf r j
  have hj1 := ofHodge_u_intCast hf r (j + 1)
  change (r.1.IsIrregular (j + 1) ∧ 0 < r.1.gap j) ↔
    (0 < (ofHodge hf r).u j ∧ (ofHodge hf r).u (j + 1) = 0)
  change (r.1.upper (j + 1) = r.1.lower (j + 1) ∧ 0 < r.1.gap j) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · have hcast : (0 : Int) < ((ofHodge hf r).u j : Int) := by simpa only [hj] using h2
    exact_mod_cast hcast
  · have hgapzero : r.1.gap (j + 1) = 0 := by
      change r.1.upper (j + 1) - r.1.lower (j + 1) = 0
      omega
    have hcast : ((ofHodge hf r).u (j + 1) : Int) = 0 := by
      rw [hj1, hgapzero]
    exact_mod_cast hcast
  · have hcast : ((ofHodge hf r).u (j + 1) : Int) = 0 := by exact_mod_cast h2
    have hgapzero : r.1.gap (j + 1) = 0 := by rw [← hj1]; exact hcast
    change r.1.upper (j + 1) = r.1.lower (j + 1)
    change r.1.upper (j + 1) - r.1.lower (j + 1) = 0 at hgapzero
    omega
  · have hcast : (0 : Int) < ((ofHodge hf r).u j : Int) := by exact_mod_cast h1
    rwa [hj] at hcast

/-- Hodge validity for `theta_j` is exactly phantom-coordinate validity. -/
theorem thetaValid_iff_ofHodge {p f : Nat} (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) :
    r.ThetaValid j ↔ (ofHodge hf r).ThetaValid j := by
  have hj := ofHodge_u_intCast hf r j
  have hj1 := ofHodge_u_intCast hf r (j + 1)
  change (r.1.IsIrregular (j + 1) ∧ r.1.gap j < (p : Int)) ↔
    ((ofHodge hf r).u j < p ∧ (ofHodge hf r).u (j + 1) = 0)
  change (r.1.upper (j + 1) = r.1.lower (j + 1) ∧ r.1.gap j < (p : Int)) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · have hcast : ((ofHodge hf r).u j : Int) < (p : Int) := by simpa only [hj] using h2
    exact_mod_cast hcast
  · have hgapzero : r.1.gap (j + 1) = 0 := by
      change r.1.upper (j + 1) - r.1.lower (j + 1) = 0
      omega
    have hcast : ((ofHodge hf r).u (j + 1) : Int) = 0 := by
      rw [hj1, hgapzero]
    exact_mod_cast hcast
  · have hcast : ((ofHodge hf r).u (j + 1) : Int) = 0 := by exact_mod_cast h2
    have hgapzero : r.1.gap (j + 1) = 0 := by rw [← hj1]; exact hcast
    change r.1.upper (j + 1) = r.1.lower (j + 1)
    change r.1.upper (j + 1) - r.1.lower (j + 1) = 0 at hgapzero
    omega
  · have hcast : ((ofHodge hf r).u j : Int) < (p : Int) := by exact_mod_cast h1
    rwa [hj] at hcast

/-- Hodge validity for `nu_j` is exactly phantom-coordinate validity. -/
theorem nuValid_iff_ofHodge {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f)
    (j : ZMod f) : r.NuValid j ↔ (ofHodge hf r).NuValid j := by
  have hj := ofHodge_u_intCast hf r j
  change r.1.IsIrregular j ↔ (ofHodge hf r).u j = 0
  change r.1.upper j = r.1.lower j ↔ _
  constructor
  · intro h
    have hgapzero : r.1.gap j = 0 := by
      change r.1.upper j - r.1.lower j = 0
      omega
    have hcast : ((ofHodge hf r).u j : Int) = 0 := by rw [hj, hgapzero]
    exact_mod_cast hcast
  · intro h
    have hcast : ((ofHodge hf r).u j : Int) = 0 := by exact_mod_cast h
    have hgapzero : r.1.gap j = 0 := by rw [← hj]; exact hcast
    change r.1.upper j - r.1.lower j = 0 at hgapzero
    omega

/-- The operation `mu_j` on phantom Serre weights. -/
def mu {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.MuValid j) : PhantomWeight p f where
  u i :=
    if i = j then sigma.u i - 1
    else if i = j + 1 then sigma.u i + p
    else sigma.u i
  u_le i := by
    have hsucc : j + 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = (j + 1) - j := by ring
        _ = 0 := by rw [h]; simp
    by_cases hij : i = j
    · subst i
      simp only [if_pos]
      exact le_trans (Nat.sub_le _ _) (sigma.u_le j)
    · by_cases hij1 : i = j + 1
      · subst i
        simp only [hsucc, if_false, if_pos, valid.2, zero_add, le_refl]
      · simp only [hij, hij1, if_false]
        exact sigma.u_le i
  t := sigma.t

/-- The operation `theta_j` on phantom Serre weights. -/
def theta {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j) : PhantomWeight p f where
  u i :=
    if i = j then sigma.u i + 1
    else if i = j + 1 then sigma.u i + p
    else sigma.u i
  u_le i := by
    have hsucc : j + 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = (j + 1) - j := by ring
        _ = 0 := by rw [h]; simp
    by_cases hij : i = j
    · subst i
      simp only [if_pos]
      have hvalid : sigma.u j < p := valid.1
      omega
    · by_cases hij1 : i = j + 1
      · subst i
        simp only [hsucc, if_false, if_pos, valid.2, zero_add, le_refl]
      · simp only [hij, hij1, if_false]
        exact sigma.u_le i
  t := sigma.t - inversePower p f hf j

/-- The operation `nu_j` on phantom Serre weights. -/
def nu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.NuValid j) : PhantomWeight p f where
  u i :=
    if i = j then sigma.u i + 1
    else if i = j + 1 then p - sigma.u i
    else sigma.u i
  u_le i := by
    have hsucc : j + 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = (j + 1) - j := by ring
        _ = 0 := by rw [h]; simp
    by_cases hij : i = j
    · subst i
      have hvalid : sigma.u j = 0 := by simpa [NuValid] using valid
      simp only [if_pos, hvalid, zero_add]
      exact hp
    · by_cases hij1 : i = j + 1
      · subst i
        simp only [hsucc, if_false, if_pos]
        exact Nat.sub_le p (sigma.u (j + 1))
      · simp only [hij, hij1, if_false]
        exact sigma.u_le i
  t := sigma.t - inversePower p f hf j +
    (sigma.u (j + 1) : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1)

/-- The translation exponent of a function supported at one cyclic index. -/
theorem translationExponent_single {p f : Nat} (hf : 2 ≤ f)
    (j : ZMod f) (a : Int) :
    translationExponent p f hf (fun i ↦ if i = j then a else 0) =
      (a : ZMod (p ^ f - 1)) * inversePower p f hf j := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp [translationExponent]

/-- The translation exponent of a function supported at two adjacent cyclic indices. -/
theorem translationExponent_adjacent {p f : Nat} (hf : 2 ≤ f)
    (j : ZMod f) (a b : Int) :
    translationExponent p f hf
        (fun i ↦ if i = j then a else if i = j + 1 then b else 0) =
      (a : ZMod (p ^ f - 1)) * inversePower p f hf j +
        (b : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) := by
  letI : NeZero f := ⟨by omega⟩
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  classical
  have hfun : (fun i : ZMod f ↦ if i = j then a else if i = j + 1 then b else 0) =
      (fun i ↦ if i = j then a else 0) +
        (fun i ↦ if i = j + 1 then b else 0) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [hsucc.symm]
    · by_cases hij1 : i = j + 1
      · subst i
        simp [hsucc]
      · simp [hij, hij1]
  rw [hfun, translationExponent_add, translationExponent_single,
    translationExponent_single]

/-- Phantom encoding commutes with the valid Hodge operation `mu_j`. -/
theorem ofHodge_mu {p f : Nat} (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.MuValid j) :
    ofHodge hf (r.mu hf j valid) =
      (ofHodge hf r).mu hf j ((muValid_iff_ofHodge hf r j).mp valid) := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  apply ext
  · funext i
    change (ofHodge hf (r.mu hf j valid)).u i =
      if i = j then (ofHodge hf r).u i - 1
      else if i = j + 1 then (ofHodge hf r).u i + p
      else (ofHodge hf r).u i
    by_cases hij : i = j
    · subst i
      simp only [if_pos, ofHodge, PBoundedHodgeType.mu, HodgeType.gap]
      have hnonneg : 0 ≤ r.1.upper j - r.1.lower j := sub_nonneg.mpr (r.1.ordered j)
      have hcast : (((r.1.upper j - r.1.lower j).toNat : Nat) : Int) =
          r.1.upper j - r.1.lower j := Int.toNat_of_nonneg hnonneg
      calc
        (r.1.upper j - 1 - r.1.lower j).toNat =
            ((r.1.upper j - r.1.lower j) - 1).toNat := by
          congr 1
          ring
        _ = ((((r.1.upper j - r.1.lower j).toNat : Nat) : Int) - 1).toNat := by
          rw [hcast]
        _ = (r.1.upper j - r.1.lower j).toNat - 1 := by
          simpa using (Int.toNat_sub (r.1.upper j - r.1.lower j).toNat 1)
    · by_cases hij1 : i = j + 1
      · subst i
        have hirreg := valid.1
        change r.1.upper (j + 1) = r.1.lower (j + 1) at hirreg
        simp [ofHodge, PBoundedHodgeType.mu, HodgeType.gap, hsucc, hirreg]
      · simp [ofHodge, PBoundedHodgeType.mu, HodgeType.gap, hij, hij1]
  · rfl

/-- Phantom encoding commutes with the valid Hodge operation `theta_j`. -/
theorem ofHodge_theta {p f : Nat} (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.ThetaValid j) :
    ofHodge hf (r.theta hf j valid) =
      (ofHodge hf r).theta hf j ((thetaValid_iff_ofHodge hf r j).mp valid) := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  apply ext
  · funext i
    change (ofHodge hf (r.theta hf j valid)).u i =
      if i = j then (ofHodge hf r).u i + 1
      else if i = j + 1 then (ofHodge hf r).u i + p
      else (ofHodge hf r).u i
    by_cases hij : i = j
    · subst i
      simp only [if_pos, ofHodge, PBoundedHodgeType.theta, HodgeType.gap]
      simp only [hsucc.symm, if_false]
      have hnonneg : 0 ≤ r.1.upper j - r.1.lower j := sub_nonneg.mpr (r.1.ordered j)
      have hcast : (((r.1.upper j - r.1.lower j).toNat : Nat) : Int) =
          r.1.upper j - r.1.lower j := Int.toNat_of_nonneg hnonneg
      rw [show r.1.upper j - (r.1.lower j - 1) =
        (r.1.upper j - r.1.lower j) + 1 by ring, ← hcast]
      omega
    · by_cases hij1 : i = j + 1
      · subst i
        have hirreg := valid.1
        change r.1.upper (j + 1) = r.1.lower (j + 1) at hirreg
        simp [ofHodge, PBoundedHodgeType.theta, HodgeType.gap, hsucc, hirreg]
      · simp [ofHodge, PBoundedHodgeType.theta, HodgeType.gap, hij, hij1]
  · change translationExponent p f hf (r.theta hf j valid).1.lower =
      translationExponent p f hf r.1.lower - inversePower p f hf j
    have hlower : (r.theta hf j valid).1.lower =
        r.1.lower + fun i ↦ if i = j then (-1 : Int) else 0 := by
      funext i
      change (if i = j then r.1.lower i - 1 else r.1.lower i) =
        r.1.lower i + if i = j then (-1 : Int) else 0
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
    rw [hlower, translationExponent_add, translationExponent_single]
    simp [sub_eq_add_neg]

/-- Phantom encoding commutes with the valid Hodge operation `nu_j`. -/
theorem ofHodge_nu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.NuValid j) :
    ofHodge hf (r.nu hp hf j valid) =
      (ofHodge hf r).nu hp hf j ((nuValid_iff_ofHodge hf r j).mp valid) := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  apply ext
  · funext i
    change (ofHodge hf (r.nu hp hf j valid)).u i =
      if i = j then (ofHodge hf r).u i + 1
      else if i = j + 1 then p - (ofHodge hf r).u i
      else (ofHodge hf r).u i
    by_cases hij : i = j
    · subst i
      have hirreg := valid
      change r.1.upper j = r.1.lower j at hirreg
      simp [ofHodge, PBoundedHodgeType.nu, HodgeType.gap, hirreg]
    · by_cases hij1 : i = j + 1
      · subst i
        simp only [hsucc, if_false, if_pos, ofHodge, PBoundedHodgeType.nu,
          HodgeType.gap]
        have hnonneg : 0 ≤ r.1.upper (j + 1) - r.1.lower (j + 1) :=
          sub_nonneg.mpr (r.1.ordered (j + 1))
        have hcast : (((r.1.upper (j + 1) - r.1.lower (j + 1)).toNat : Nat) : Int) =
            r.1.upper (j + 1) - r.1.lower (j + 1) := Int.toNat_of_nonneg hnonneg
        rw [show r.1.lower (j + 1) + (p : Int) - r.1.upper (j + 1) =
          (p : Int) - (r.1.upper (j + 1) - r.1.lower (j + 1)) by ring]
        calc
          ((p : Int) - (r.1.upper (j + 1) - r.1.lower (j + 1))).toNat =
              ((p : Int) -
                (((r.1.upper (j + 1) - r.1.lower (j + 1)).toNat : Nat) : Int)).toNat := by
            congr 2
            exact hcast.symm
          _ = p - (r.1.upper (j + 1) - r.1.lower (j + 1)).toNat :=
            Int.toNat_sub p (r.1.upper (j + 1) - r.1.lower (j + 1)).toNat
      · simp [ofHodge, PBoundedHodgeType.nu, HodgeType.gap, hij, hij1]
  · change translationExponent p f hf (r.nu hp hf j valid).1.lower =
      translationExponent p f hf r.1.lower - inversePower p f hf j +
        ((ofHodge hf r).u (j + 1) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + 1)
    have hlower : (r.nu hp hf j valid).1.lower =
        r.1.lower + fun i ↦
          if i = j then (-1 : Int)
          else if i = j + 1 then ((ofHodge hf r).u (j + 1) : Int)
          else 0 := by
      funext i
      change (if i = j then r.1.lower i - 1
        else if i = j + 1 then r.1.upper i else r.1.lower i) =
        r.1.lower i + if i = j then (-1 : Int)
          else if i = j + 1 then ((ofHodge hf r).u (j + 1) : Int) else 0
      by_cases hij : i = j
      · subst i
        simp [sub_eq_add_neg]
      · by_cases hij1 : i = j + 1
        · subst i
          simp only [hsucc, if_false, if_pos]
          rw [ofHodge_u_intCast hf r (j + 1)]
          simp [HodgeType.gap]
        · simp [hij, hij1]
    rw [hlower, translationExponent_add, translationExponent_adjacent]
    simp [sub_eq_add_neg, add_assoc]

/-- On a local coordinate pair `(1, 0)`, `nu_j` is a left inverse to `mu_j`. -/
theorem nu_mu_inverse {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (huj : sigma.u j = 1) (huj1 : sigma.u (j + 1) = 0) :
    ∃ hmu : sigma.MuValid j, ∃ hnu : (sigma.mu hf j hmu).NuValid j,
      (sigma.mu hf j hmu).nu hp hf j hnu = sigma := by
  have hmu : sigma.MuValid j := ⟨by omega, huj1⟩
  refine ⟨hmu, ?_⟩
  have hnu : (sigma.mu hf j hmu).NuValid j := by
    simp [NuValid, mu, huj]
  refine ⟨hnu, ?_⟩
  have hone : (1 : ZMod f) ≠ 0 := by
    rw [Ne, ZMod.one_eq_zero_iff]
    omega
  have hsucc : j + 1 ≠ j := by
    intro h
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  apply ext
  · funext i
    by_cases hij : i = j
    · subst i
      simp [nu, mu, huj]
    · by_cases hij1 : i = j + 1
      · subst i
        simp [nu, mu, hsucc, huj1]
      · simp [nu, mu, hij, hij1]
  · simp [nu, mu, huj1, hone, inversePower_succ p f hp hf j]

/-- On a local coordinate pair `(0, p)`, `mu_j` is a left inverse to `nu_j`. -/
theorem mu_nu_inverse {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (huj : sigma.u j = 0) (huj1 : sigma.u (j + 1) = p) :
    ∃ hnu : sigma.NuValid j, ∃ hmu : (sigma.nu hp hf j hnu).MuValid j,
      (sigma.nu hp hf j hnu).mu hf j hmu = sigma := by
  have hnu : sigma.NuValid j := huj
  refine ⟨hnu, ?_⟩
  have hmu : (sigma.nu hp hf j hnu).MuValid j := by
    constructor
    · simp [nu, huj]
    · have hsucc : j + 1 ≠ j := by
        intro h
        have hone : (1 : ZMod f) ≠ 0 := by
          rw [Ne, ZMod.one_eq_zero_iff]
          omega
        apply hone
        calc
          (1 : ZMod f) = (j + 1) - j := by ring
          _ = 0 := by rw [h]; simp
      simp [nu, hsucc, huj1]
  refine ⟨hmu, ?_⟩
  have hone : (1 : ZMod f) ≠ 0 := by
    rw [Ne, ZMod.one_eq_zero_iff]
    omega
  have hsucc : j + 1 ≠ j := by
    intro h
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  apply ext
  · funext i
    by_cases hij : i = j
    · subst i
      simp [mu, nu, huj]
    · by_cases hij1 : i = j + 1
      · subst i
        simp [mu, nu, hsucc, huj1]
      · simp [mu, nu, hij, hij1]
  · simp [mu, nu, huj1, inversePower_succ p f hp hf j]

/-- On a Hodge-coordinate pair `(1, 0)`, the composite `nu_j (mu_j r)` lies in
the translation class of `r`. -/
theorem hodge_nu_mu_translationEquivalent {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f)
    (huj : r.1.gap j = 1) (huj1 : r.1.gap (j + 1) = 0) :
    ∃ hmu : r.MuValid j, ∃ hnu : (r.mu hf j hmu).NuValid j,
      TranslationEquivalent hf r ((r.mu hf j hmu).nu hp hf j hnu) := by
  have hirreg : r.1.IsIrregular (j + 1) := by
    change r.1.upper (j + 1) = r.1.lower (j + 1)
    change r.1.upper (j + 1) - r.1.lower (j + 1) = 0 at huj1
    omega
  have hmu : r.MuValid j := ⟨hirreg, by omega⟩
  refine ⟨hmu, ?_⟩
  have hnu : (r.mu hf j hmu).NuValid j := by
    change (r.mu hf j hmu).1.upper j = (r.mu hf j hmu).1.lower j
    simp only [PBoundedHodgeType.mu, if_pos]
    change r.1.upper j - r.1.lower j = 1 at huj
    omega
  refine ⟨hnu, ?_⟩
  have huj' : (ofHodge hf r).u j = 1 := by
    have hcast := ofHodge_u_intCast hf r j
    rw [huj] at hcast
    exact_mod_cast hcast
  have huj1' : (ofHodge hf r).u (j + 1) = 0 := by
    have hcast := ofHodge_u_intCast hf r (j + 1)
    rw [huj1] at hcast
    exact_mod_cast hcast
  rcases nu_mu_inverse hp hf (ofHodge hf r) j huj' huj1' with
    ⟨hmu', hnu', hinverse⟩
  apply (translationEquivalent_iff_ofHodge_eq hf _ _).mpr
  simpa only [ofHodge_nu, ofHodge_mu] using hinverse.symm

/-- On a Hodge-coordinate pair `(0, p)`, the composite `mu_j (nu_j r)` lies in
the translation class of `r`. -/
theorem hodge_mu_nu_translationEquivalent {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f)
    (huj : r.1.gap j = 0) (huj1 : r.1.gap (j + 1) = p) :
    ∃ hnu : r.NuValid j, ∃ hmu : (r.nu hp hf j hnu).MuValid j,
      TranslationEquivalent hf r ((r.nu hp hf j hnu).mu hf j hmu) := by
  have hnu : r.NuValid j := by
    change r.1.upper j = r.1.lower j
    change r.1.upper j - r.1.lower j = 0 at huj
    omega
  refine ⟨hnu, ?_⟩
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hmu : (r.nu hp hf j hnu).MuValid j := by
    constructor
    · change (r.nu hp hf j hnu).1.upper (j + 1) =
        (r.nu hp hf j hnu).1.lower (j + 1)
      simp only [PBoundedHodgeType.nu, hsucc, if_false, if_pos]
      change r.1.upper (j + 1) - r.1.lower (j + 1) = p at huj1
      omega
    · change 0 < (r.nu hp hf j hnu).1.gap j
      simp only [HodgeType.gap, PBoundedHodgeType.nu, if_pos]
      change r.1.upper j - r.1.lower j = 0 at huj
      omega
  refine ⟨hmu, ?_⟩
  have huj' : (ofHodge hf r).u j = 0 := by
    have hcast := ofHodge_u_intCast hf r j
    rw [huj] at hcast
    exact_mod_cast hcast
  have huj1' : (ofHodge hf r).u (j + 1) = p := by
    have hcast := ofHodge_u_intCast hf r (j + 1)
    rw [huj1] at hcast
    exact_mod_cast hcast
  rcases mu_nu_inverse hp hf (ofHodge hf r) j huj' huj1' with
    ⟨hnu', hmu', hinverse⟩
  apply (translationEquivalent_iff_ofHodge_eq hf _ _).mpr
  simpa only [ofHodge_mu, ofHodge_nu] using hinverse.symm

/-- A directed generating step for equivalence of phantom weights: an invertible `mu` or `nu`. -/
def InvertibleStep {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma tau : PhantomWeight p f) : Prop :=
  (∃ (j : ZMod f) (valid : sigma.MuValid j),
      sigma.u j = 1 ∧ tau = sigma.mu hf j valid) ∨
  (∃ (j : ZMod f) (valid : sigma.NuValid j),
      sigma.u (j + 1) = p ∧ tau = sigma.nu hp hf j valid)

/-- The equivalence relation generated by invertible operations on phantom weights. -/
def Equivalent {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f) :
    PhantomWeight p f → PhantomWeight p f → Prop :=
  Relation.EqvGen (InvertibleStep hp hf)

/-- Phantom-weight equivalence is reflexive, symmetric, and transitive. -/
theorem equivalent_isEquivalence {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f) :
    Equivalence (@Equivalent p f hp hf) :=
  Relation.EqvGen.is_equivalence _

end PhantomWeight

end KLSposet
