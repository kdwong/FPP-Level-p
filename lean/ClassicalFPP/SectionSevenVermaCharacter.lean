import ClassicalFPP.SectionFiveHighestWeightComparison
import ClassicalFPP.SectionFiveHighestIrreducible
import ClassicalFPP.DominantCharacter

/-! A common central character determines the highest weight in a
finite-dimensional module for the derived compact Lie algebra. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "P" => positiveRootSubalgebra C.h C.positiveElement
local notation "B" => nonnegativeRootSubalgebra C.h C.positiveElement
local notation "N" => positiveRootSubalgebra C.h (-C.positiveElement)


open private ClassicalFPP.SectionFive.highest_vector_borel_eigen
  from ClassicalFPP.SectionFiveHighestWeightComparison

theorem borel_sum : (B).toSubmodule = C.h.toSubmodule ⊔ (P).toSubmodule := by
  apply nonnegative_rootSubalgebra_eq_cartan_sup_positive
  intro a ha hz
  by_contra hn
  let β : LieModule.Weight ℂ C.h g := ⟨a, ha⟩
  exact C.regular ⟨β, by simpa [LieSubalgebra.root] using
    (show β.IsNonZero from fun he ↦ hn (DFunLike.coe_injective he))⟩ hz

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
    [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
    [SMulCommClass (UniversalEnvelopingAlgebra ℂ g) ℂ V] [Module.Finite ℂ V]

theorem strict_highest (χ : Module.Dual ℂ C.h) (v : V) (hv : v ≠ 0)
    (hvc : ∀ Y : C.h, ι (Y : g) • v = χ Y • v)
    (hvp : ∀ X : P, ι (X : g) • v = 0)
    (α : C.h.root) (ha : α ∈ C.rootBase.support) :
    0 < (C.rootSystem.coroot' α (χ + C.rho)).re := by
  have hρ : C.rootSystem.coroot' α C.rho = 1 := by
    have hf : Finset.univ.filter C.rootBase.IsPos = Finset.univ.filter
        (fun a : C.h.root ↦ 0 < (a.1 C.positiveElement).re) :=
      Finset.filter_congr fun a _ ↦ C.rootBase_isPos_iff a
    have t := simple_coroot_complex_halfSum C.rootSystem C.rootBase α ha
    rw [hf] at t
    exact t
  obtain ⟨m,hm⟩ := enveloping_highest_weight_coroot_nat C.h C.positiveElement χ
    v hv hvc hvp α ((C.rootBase_isPos_iff α).mp (C.rootBase.isPos_of_mem_support ha))
  rw [map_add, hρ, show C.rootSystem.coroot' α χ = (m : ℂ) from hm, Complex.add_re,
    Complex.natCast_re, Complex.one_re]
  positivity

theorem highest_character_unique
    (χ ψ : Module.Dual ℂ C.h) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvc : ∀ Y : C.h, ι (Y : g) • v = χ Y • v)
    (hwc : ∀ Y : C.h, ι (Y : g) • w = ψ Y • w)
    (hvp : ∀ X : P, ι (X : g) • v = 0)
    (hwp : ∀ X : P, ι (X : g) • w = 0)
    (ζ : C.Center →ₐ[ℂ] ℂ) (hζ : ∀ (z : C.Center) (x : V), z.val • x = ζ z • x) :
    ψ = χ := by
  let h := C.h
  let H := C.positiveElement
  obtain ⟨hc, hb, hp, d, hd, hdp⟩ := exists_nonnegativeRootSubalgebra_inducing_action h H C.regular χ
  obtain ⟨_, hb', hp', e, he, hep⟩ := exists_nonnegativeRootSubalgebra_inducing_action h H C.regular ψ
  have hd' (Y : h) : d (h.inclusion hb Y) 1 = χ Y := by simpa using hd Y 1
  have he' (Y : h) : e (h.inclusion hb Y) 1 = ψ Y := by simpa using he Y 1
  have hvb := ClassicalFPP.SectionFive.highest_vector_borel_eigen h (P) (B) hb hp (borel_sum C) d χ hd'
    (fun X ↦ hdp X 1) v hvc hvp
  have hwb := ClassicalFPP.SectionFive.highest_vector_borel_eigen h (P) (B) hb hp (borel_sum C) e ψ he'
    (fun X ↦ hep X 1) w hwc hwp
  have hneg (a : h.root) : (a.1 (-H)).re ≠ 0 := by
    simpa only [map_neg, Complex.neg_re, neg_ne_zero] using C.regular a
  obtain ⟨p, hproj, _⟩ := existsUnique_opposite_harishChandra_projection_positive h (-H) hneg
  obtain ⟨a, ha⟩ := highest_weights_same_shifted_orbit h (B) hb H hc d
    (cartanWeightLieHom h χ) hd' p hproj hneg e (cartanWeightLieHom h ψ) he'
    v w hv hw hvb hwb ζ hζ
  rw [cartan_halfSum_neg h H, sub_neg_eq_add, sub_neg_eq_add] at ha
  change χ + C.rho = a • (ψ + C.rho) at ha
  have ha1 := weyl_eq_one_of_strictly_dominant_translate C.rootSystem C.rootBase
    (strict_highest C ψ w hw hwc hwp) a
    (by rw [← ha]; exact fun i hi ↦ (strict_highest C χ v hv hvc hvp i hi).le)
  rw [ha1, one_smul] at ha
  exact (add_right_cancel ha).symm

end ClassicalFPP.SectionSeven
