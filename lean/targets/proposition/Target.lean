import Mathlib

open Polynomial
open scoped Ideal

private noncomputable local instance {K : Type*} [Field K] : NormalizationMonoid K := by
  classical
  infer_instance

private noncomputable local instance {K : Type*} [Field K] : NormalizedGCDMonoid K[X] := by
  classical
  exact normalizedGCDMonoidOfExistsGCD fun p q =>
    ⟨EuclideanDomain.gcd p q, fun d =>
      ⟨fun h => EuclideanDomain.dvd_gcd h.1 h.2,
        fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
          h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩⟩⟩

private abbrev principal {R : Type*} [CommRing R] (f : R) : Ideal R :=
  Ideal.span {f}

private abbrev Residue {R : Type*} [CommRing R] (f : R) :=
  R ⧸ principal f

private theorem mk_eq_iff_dvd {R : Type*} [CommRing R] {f a b : R} :
    Ideal.Quotient.mk (principal f) a = Ideal.Quotient.mk (principal f) b ↔ f ∣ a - b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

private noncomputable def remEquiv {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    Residue f ≃ {r : K[X] // r.degree < f.degree} where
  toFun := Quotient.lift
    (fun a => ⟨a %ₘ f, degree_modByMonic_lt _ hf⟩)
    (fun _ _ h => Subtype.ext (modByMonic_eq_of_dvd_sub hf
      (mk_eq_iff_dvd.mp (Quotient.sound h))))
  invFun r := Ideal.Quotient.mk _ r.val
  left_inv := fun a => Quotient.inductionOn' a (fun p =>
    mk_eq_iff_dvd.mpr (dvd_modByMonic_sub p f))
  right_inv r := Subtype.ext ((modByMonic_eq_self_iff hf).mpr r.property)

private noncomputable def residueGcd {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (x : Residue f) : K[X] :=
  GCDMonoid.gcd ((remEquiv hf x).val) f

private theorem residueGcd_mk {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (a : K[X]) : residueGcd hf (Ideal.Quotient.mk _ a) = GCDMonoid.gcd a f := by
  change GCDMonoid.gcd (a %ₘ f) f = GCDMonoid.gcd a f
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · apply dvd_gcd _ (gcd_dvd_right _ _)
    have h := dvd_sub (gcd_dvd_left (a %ₘ f) f)
      ((gcd_dvd_right (a %ₘ f) f).trans (dvd_modByMonic_sub a f))
    simpa using h
  · apply dvd_gcd _ (gcd_dvd_right _ _)
    -- A common divisor of a and f also divides the remainder.
    rw [modByMonic_eq_sub_mul_div]
    exact dvd_sub (gcd_dvd_left _ _) ((gcd_dvd_right _ _).mul_right _)

private noncomputable def gcdGraph {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (D : Set K[X]) (hD : f ∉ D) : SimpleGraph (Residue f) where
  Adj x y := residueGcd hf (x - y) ∈ D
  symm := by
    constructor
    intro x y
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h b =>
    change residueGcd hf (Ideal.Quotient.mk _ a - Ideal.Quotient.mk _ b) ∈ D →
      residueGcd hf (Ideal.Quotient.mk _ b - Ideal.Quotient.mk _ a) ∈ D
    rw [← map_sub, ← map_sub, residueGcd_mk, residueGcd_mk,
      ← neg_sub a b, neg_gcd]
    exact id
  loopless := by
    constructor
    intro x
    rw [sub_self, ← map_zero (Ideal.Quotient.mk (principal f)), residueGcd_mk,
      gcd_zero_left, hf.normalize_eq_self]
    exact hD

/-- The assertion in Remark 5.14. Monic representatives encode divisors up to associates. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (f : K[X]) (hf : f.Monic), ¬ IsUnit f →
    (∀ p q : K[X], p.Monic → q.Monic → Irreducible p → Irreducible q →
      p ∣ f → q ∣ f → p ≠ q → p.natDegree ≠ q.natDegree) →
    ∀ D₁ D₂ : Set K[X],
      D₁ ⊆ {d | d.Monic ∧ d ∣ f} → D₂ ⊆ {d | d.Monic ∧ d ∣ f} →
      ∀ (h₁ : f ∉ D₁) (h₂ : f ∉ D₂), D₁ ≠ D₂ →
        ¬ Nonempty (gcdGraph hf D₁ h₁ ≃g gcdGraph hf D₂ h₂)
