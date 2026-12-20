import ClassicalFPP.SectionFiveHighestCentralCharacter
import ClassicalFPP.SectionFiveMinusculeHalfSum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VermaSingularVectors

/-! A common central character determines a dominant symplectic highest weight. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem cartan_halfSum_neg (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) :
    (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 (-H)).re),
        (IsKilling.rootSystem h).root α =
      -((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re),
        (IsKilling.rootSystem h).root α) := by
  let P := IsKilling.rootSystem h
  letI := P.indexNeg
  let e := Function.Involutive.toPerm (fun α : h.root ↦ -α) neg_neg
  have hn (α : h.root) : P.root (-α) = -P.root α := by
    change P.root (P.reflectionPerm α α) = -P.root α
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  rw [← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_equiv e
  · intro α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 0 < (P.root α (-H)).re ↔ 0 < (P.root (-α) H).re
    rw [hn]
    simp only [map_neg, LinearMap.neg_apply]
  · intro α _
    change P.root α = -P.root (-α)
    rw [hn, neg_neg]

private theorem highest_vector_borel_eigen
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V]
    (h p b : LieSubalgebra ℂ g) (hb : h ≤ b) (hp : p ≤ b)
    (hsum : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hdp : ∀ X : p, d (p.inclusion hp X) 1 = 0)
    (v : V) (hv : ∀ Y : h, ι (Y : g) • v = χ Y • v)
    (hvp : ∀ X : p, ι (X : g) • v = 0) :
    ∀ X : b, ι (X : g) • v = d X 1 • v := by
  intro X
  have hmem : (X : g) ∈ h.toSubmodule ⊔ p.toSubmodule := by rw [← hsum]; exact X.property
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hmem
  let Yh : h := ⟨Y, hY⟩
  let Zp : p := ⟨Z, hZ⟩
  have hX : X = h.inclusion hb Yh + p.inclusion hp Zp := Subtype.ext hYZ.symm
  have hdX : d X 1 = χ Yh := by
    rw [hX, map_add, LinearMap.add_apply, hd, hdp, add_zero]
  rw [← hYZ, map_add, add_smul, hv Yh, hvp Zp, add_zero, hdX]

def cartanWeightLieHom (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (χ : Module.Dual ℂ h) : h →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := χ
  map_lie' := by
    intro X Y
    simp [trivial_lie_zero, LieRing.of_associative_ring_bracket, mul_comm]

theorem dominant_highest_weights_eq_of_centralCharacter {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (UniversalEnvelopingAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)) V]
    [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)) V]
    [SMulCommClass (UniversalEnvelopingAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)) ℂ V]
    (base : (IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))).Base)
    (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem _).root i = minusculeSimpleWeight (s i))
    (H : minusculeCartan (I := Fin (n + 1)))
    (hreg : ∀ α : (minusculeCartan (I := Fin (n + 1))).root, (α.1 H).re ≠ 0)
    (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (μ ν : Weight (n + 1)) (hμ : Antitone μ) (hν : Antitone ν)
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvc : ∀ Y : minusculeCartan (I := Fin (n + 1)),
      ι (Y : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) • v =
        minusculeRowWeight (fun i ↦ (μ i : ℂ)) Y • v)
    (hwc : ∀ Y : minusculeCartan (I := Fin (n + 1)),
      ι (Y : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) • w =
        minusculeRowWeight (fun i ↦ (ν i : ℂ)) Y • w)
    (hvp : ∀ X : positiveRootSubalgebra _ H,
      ι (X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) • v = 0)
    (hwp : ∀ X : positiveRootSubalgebra _ H,
      ι (X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) • w = 0)
    (ζ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)) →ₐ[ℂ] ℂ)
    (hζ : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ))) (x : V), z.val • x = ζ z • x) : μ = ν := by
  let h := minusculeCartan (I := Fin (n + 1))
  let b := nonnegativeRootSubalgebra h H
  let p := positiveRootSubalgebra h H
  let χ := cartanWeightLieHom h (minusculeRowWeight fun i ↦ (μ i : ℂ))
  let ψ := cartanWeightLieHom h (minusculeRowWeight fun i ↦ (ν i : ℂ))
  obtain ⟨hc, hb, hp, d, hd, hdp⟩ := exists_nonnegativeRootSubalgebra_inducing_action h H hreg χ.toLinearMap
  obtain ⟨_, hb', hp', e, he, hep⟩ := exists_nonnegativeRootSubalgebra_inducing_action h H hreg ψ.toLinearMap
  have hd' (Y : h) : d (h.inclusion hb Y) 1 = χ Y := by simpa using hd Y 1
  have he' (Y : h) : e (h.inclusion hb Y) 1 = ψ Y := by simpa using he Y 1
  have hreg' (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (hz : (a H).re = 0) : a = 0 := by
    by_contra hn
    let β : LieModule.Weight ℂ h (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) := ⟨a, ha⟩
    let α : h.root := ⟨β, by simpa [LieSubalgebra.root] using
      (show β.IsNonZero from fun hh ↦ hn (DFunLike.coe_injective hh))⟩
    exact hreg α hz
  have hsum : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule :=
    nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg'
  have hvb := highest_vector_borel_eigen h p b hb hp hsum d χ.toLinearMap hd'
    (fun X ↦ by simpa using hdp X 1) v hvc hvp
  have hwb := highest_vector_borel_eigen h p b hb hp hsum e ψ.toLinearMap he'
    (fun X ↦ by simpa using hep X 1) w hwc hwp
  have hneg : ∀ α : h.root, (α.1 (-H)).re ≠ 0 := by
    intro α
    simpa only [map_neg, Complex.neg_re, neg_ne_zero] using hreg α
  obtain ⟨pHC, hpHC, _⟩ := existsUnique_opposite_harishChandra_projection_positive h (-H) hneg
  obtain ⟨a, ha⟩ := highest_weights_same_shifted_orbit h b hb H hc d χ hd' pHC hpHC
    hneg e ψ he' v w hv hw hvb hwb ζ hζ
  have hρ : (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 (-H)).re), (IsKilling.rootSystem h).root α =
      -minusculeRho base := by
    rw [cartan_halfSum_neg h H]
    congr 2
    exact Finset.sum_congr (by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hbase α).symm) (fun _ _ ↦ rfl)
  rw [hρ, sub_neg_eq_add, sub_neg_eq_add] at ha
  exact minuscule_dominant_shifted_weyl_eq base s hcoord μ ν hμ hν a ha

end ClassicalFPP.SectionFive
