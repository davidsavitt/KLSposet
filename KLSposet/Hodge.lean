import Mathlib

set_option autoImplicit false

namespace KLSposet

/-- A rank-two Hodge type indexed by `ZMod f`. -/
-- KLSposet.HodgeType formalizes \label{def:hodge-type} in poset.tex.
structure HodgeType (f : Nat) where
  upper : ZMod f → Int
  lower : ZMod f → Int
  ordered : ∀ i, lower i ≤ upper i

namespace HodgeType

/-- The difference of the two labeled weights. -/
def gap {f : Nat} (r : HodgeType f) (i : ZMod f) : Int :=
  r.upper i - r.lower i

/-- Every labeled weight difference is at most `p`. -/
-- KLSposet.HodgeType.IsPBounded formalizes \label{def:hodge-type} in poset.tex.
def IsPBounded {f : Nat} (p : Nat) (r : HodgeType f) : Prop :=
  ∀ i, r.gap i ≤ (p : Int)

/-- Every labeled weight difference is strictly positive. -/
-- KLSposet.HodgeType.IsRegular formalizes \label{def:hodge-type} in poset.tex.
def IsRegular {f : Nat} (r : HodgeType f) : Prop :=
  ∀ i, 0 < r.gap i

/-- Simultaneously translate both weights at every embedding. -/
-- KLSposet.HodgeType.translate formalizes \label{def:hodge-type} in poset.tex.
def translate {f : Nat} (r : HodgeType f) (shift : ZMod f → Int) : HodgeType f where
  upper i := r.upper i + shift i
  lower i := r.lower i + shift i
  ordered i := by simpa [add_comm] using add_le_add_right (r.ordered i) (shift i)

/-- The constant Hodge type whose two weights are `(g, 0)`. -/
def constantGap (f g : Nat) : HodgeType f where
  upper _ := (g : Int)
  lower _ := 0
  ordered _ := Int.natCast_nonneg g

/-- The scalar, or unramified, constant Hodge type. -/
-- KLSposet.HodgeType.unramified formalizes \label{def:hodge-type} in poset.tex.
def unramified (f : Nat) : HodgeType f :=
  constantGap f 0

/-- The Barsotti--Tate constant Hodge type. -/
-- KLSposet.HodgeType.barsottiTate formalizes \label{def:hodge-type} in poset.tex.
def barsottiTate (f : Nat) : HodgeType f :=
  constantGap f 1

/-- The critical constant Hodge type. -/
-- KLSposet.HodgeType.critical formalizes \label{def:hodge-type} in poset.tex.
def critical (p f : Nat) : HodgeType f :=
  constantGap f (p - 1)

/-- The Steinberg constant Hodge type. -/
-- KLSposet.HodgeType.steinberg formalizes \label{def:hodge-type} in poset.tex.
def steinberg (p f : Nat) : HodgeType f :=
  constantGap f p

/-- A Hodge type is a translation of another one. -/
def IsTranslationOf {f : Nat} (r base : HodgeType f) : Prop :=
  ∃ shift : ZMod f → Int, r = base.translate shift

/-- A scalar Hodge type is a translation of the unramified type. -/
-- KLSposet.HodgeType.IsScalar formalizes \label{def:hodge-type} in poset.tex.
def IsScalar {f : Nat} (r : HodgeType f) : Prop :=
  r.IsTranslationOf (unramified f)

/-- A Barsotti--Tate Hodge type is a translation of the constant gap-one type. -/
-- KLSposet.HodgeType.IsBarsottiTate formalizes \label{def:hodge-type} in poset.tex.
def IsBarsottiTate {f : Nat} (r : HodgeType f) : Prop :=
  r.IsTranslationOf (barsottiTate f)

/-- A critical Hodge type is a translation of the constant gap-`p - 1` type. -/
-- KLSposet.HodgeType.IsCritical formalizes \label{def:hodge-type} in poset.tex.
def IsCritical {f : Nat} (p : Nat) (r : HodgeType f) : Prop :=
  r.IsTranslationOf (critical p f)

/-- A Steinberg Hodge type is a translation of the constant gap-`p` type. -/
-- KLSposet.HodgeType.IsSteinberg formalizes \label{def:hodge-type} in poset.tex.
def IsSteinberg {f : Nat} (p : Nat) (r : HodgeType f) : Prop :=
  r.IsTranslationOf (steinberg p f)

/-- The two labeled weights agree at `j`. -/
-- KLSposet.HodgeType.IsIrregular formalizes \label{def:operators} in poset.tex.
def IsIrregular {f : Nat} (r : HodgeType f) (j : ZMod f) : Prop :=
  r.upper j = r.lower j

end HodgeType

/-- A Hodge type bundled with the manuscript's `p`-boundedness condition. -/
def PBoundedHodgeType (p f : Nat) :=
  {r : HodgeType f // r.IsPBounded p}

namespace PBoundedHodgeType

/-- Validity of the partial-Hasse operation `mu` at `j`. -/
-- KLSposet.PBoundedHodgeType.MuValid formalizes \label{def:operators} in poset.tex.
def MuValid {p f : Nat} (r : PBoundedHodgeType p f) (j : ZMod f) : Prop :=
  r.1.IsIrregular (j + 1) ∧ 0 < r.1.gap j

/-- Validity of the partial-theta operation `theta` at `j`. -/
-- KLSposet.PBoundedHodgeType.ThetaValid formalizes \label{def:operators} in poset.tex.
def ThetaValid {p f : Nat} (r : PBoundedHodgeType p f) (j : ZMod f) : Prop :=
  r.1.IsIrregular (j + 1) ∧ r.1.gap j < (p : Int)

/-- Validity of the operation `nu` at `j`. -/
-- KLSposet.PBoundedHodgeType.NuValid formalizes \label{def:operators} in poset.tex.
def NuValid {p f : Nat} (r : PBoundedHodgeType p f) (j : ZMod f) : Prop :=
  r.1.IsIrregular j

/-- The valid operation `mu_j`, bundled with the proof that its output is again `p`-bounded. -/
-- KLSposet.PBoundedHodgeType.mu formalizes \label{def:operators} in poset.tex.
def mu {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f) (j : ZMod f)
    (valid : r.MuValid j) : PBoundedHodgeType p f := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  let out : HodgeType f :=
    { upper := fun i ↦
        if i = j then r.1.upper i - 1
        else if i = j + 1 then r.1.upper i + p
        else r.1.upper i
      lower := r.1.lower
      ordered := by
        intro i
        by_cases hij : i = j
        · subst i
          simp only [if_pos]
          have hgap : 0 < r.1.upper j - r.1.lower j := valid.2
          omega
        · by_cases hij1 : i = j + 1
          · subst i
            simp only [hsucc, if_false, if_pos]
            have hordered := r.1.ordered (j + 1)
            have hpnonneg : (0 : Int) ≤ p := Int.natCast_nonneg p
            omega
          · simp only [hij, hij1, if_false]
            exact r.1.ordered i }
  refine ⟨out, ?_⟩
  intro i
  change out.upper i - out.lower i ≤ (p : Int)
  by_cases hij : i = j
  · subst i
    simp only [out, if_pos]
    have := r.2 j
    change r.1.upper j - r.1.lower j ≤ (p : Int) at this
    omega
  · by_cases hij1 : i = j + 1
    · subst i
      simp only [out, hsucc, if_false, if_pos]
      have hirreg := valid.1
      change r.1.upper (j + 1) = r.1.lower (j + 1) at hirreg
      omega
    · simp only [out, hij, hij1, if_false]
      exact r.2 i

/-- The valid operation `theta_j`, bundled with the proof that its output is again `p`-bounded. -/
-- KLSposet.PBoundedHodgeType.theta formalizes \label{def:operators} in poset.tex.
def theta {p f : Nat} (hf : 2 ≤ f) (r : PBoundedHodgeType p f) (j : ZMod f)
    (valid : r.ThetaValid j) : PBoundedHodgeType p f := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  let out : HodgeType f :=
    { upper := fun i ↦
        if i = j + 1 then r.1.upper i + p else r.1.upper i
      lower := fun i ↦
        if i = j then r.1.lower i - 1 else r.1.lower i
      ordered := by
        intro i
        by_cases hij : i = j
        · subst i
          simp only [hsucc.symm, if_pos, if_false]
          have hordered := r.1.ordered j
          omega
        · by_cases hij1 : i = j + 1
          · subst i
            simp only [hsucc, if_pos, if_false]
            have hordered := r.1.ordered (j + 1)
            have hpnonneg : (0 : Int) ≤ p := Int.natCast_nonneg p
            omega
          · simp only [hij, hij1, if_false]
            exact r.1.ordered i }
  refine ⟨out, ?_⟩
  intro i
  change out.upper i - out.lower i ≤ (p : Int)
  by_cases hij : i = j
  · subst i
    simp only [out, hsucc.symm, if_pos, if_false]
    have hgap := valid.2
    change r.1.upper j - r.1.lower j < (p : Int) at hgap
    omega
  · by_cases hij1 : i = j + 1
    · subst i
      simp only [out, hsucc, if_pos, if_false]
      have hirreg := valid.1
      change r.1.upper (j + 1) = r.1.lower (j + 1) at hirreg
      omega
    · simp only [out, hij, hij1, if_false]
      exact r.2 i

/-- The valid operation `nu_j`, bundled with the proof that its output is again `p`-bounded. -/
-- KLSposet.PBoundedHodgeType.nu formalizes \label{def:operators} in poset.tex.
def nu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f)
    (valid : r.NuValid j) : PBoundedHodgeType p f := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  let out : HodgeType f :=
    { upper := fun i ↦
        if i = j then r.1.upper i
        else if i = j + 1 then r.1.lower i + p
        else r.1.upper i
      lower := fun i ↦
        if i = j then r.1.lower i - 1
        else if i = j + 1 then r.1.upper i
        else r.1.lower i
      ordered := by
        intro i
        by_cases hij : i = j
        · subst i
          simp only [if_pos]
          have hordered := r.1.ordered j
          omega
        · by_cases hij1 : i = j + 1
          · subst i
            simp only [hsucc, if_pos, if_false]
            have hbound := r.2 (j + 1)
            change r.1.upper (j + 1) - r.1.lower (j + 1) ≤ (p : Int) at hbound
            omega
          · simp only [hij, hij1, if_false]
            exact r.1.ordered i }
  refine ⟨out, ?_⟩
  intro i
  change out.upper i - out.lower i ≤ (p : Int)
  by_cases hij : i = j
  · subst i
    simp only [out, if_pos]
    have hirreg := valid
    change r.1.upper j = r.1.lower j at hirreg
    omega
  · by_cases hij1 : i = j + 1
    · subst i
      simp only [out, hsucc, if_pos, if_false]
      have hordered := r.1.ordered (j + 1)
      have hpnonneg : (0 : Int) ≤ p := Int.natCast_nonneg p
      omega
    · simp only [out, hij, hij1, if_false]
      exact r.2 i

end PBoundedHodgeType

end KLSposet
