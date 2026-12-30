import AlgebraicFPP.PairedCovector
import AlgebraicFPP.CompactChamber

/-! Real matrix units give a real split direction and a real
functional on the entire ambient Lie algebra. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SectionSix LieAlgebra RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n c : ℕ} {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "b₀" => pairedBasis n c
local notation "σ₀" => complexificationConjugation g₀
local notation "θ₀" => complexificationLieEquiv P.theta

variable (J : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
  (e : Fin c ↪ Fin n) (I : Finset (Fin c))

variable (hJ : ∀ u, complexificationConjugation g₀ (J (pairedBasis n c u)).val =
  (J (pairedBasis n c u)).val)

include hJ in
theorem pairedCovector_real (X : ℂ ⊗[ℝ] g₀) :
    pairedCovector J e I (σ₀ X) = conj (pairedCovector J e I X) := by
  let ζ := pairedCovector J e I
  let u := P.p.subtype.comp J.toLinearMap
  let f : Dual ℂ (ℂ ⊗[ℝ] g₀) :=
    { toFun := fun x ↦ conj (ζ (σ₀ x))
      map_add' := fun x y ↦ by rw [map_add,map_add,map_add]
      map_smul' := fun z x ↦ by
        simp only [complexificationConjugation_smul,map_smul,smul_eq_mul,map_mul,
          Complex.conj_conj,RingHom.id_apply] }
  have he : f.comp u = ζ.comp u := by
    apply (b₀).ext
    rintro ⟨a,i⟩
    change conj (pairedCovector J e I (σ₀ (J ((b₀) (a,i))).val)) =
      pairedCovector J e I (J ((b₀) (a,i))).val
    rw [hJ,pairedCovector_matrix]
    split <;> simp
  have h : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨k,hk,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  have h₁ : ζ k = 0 := pairedCovector_compact J e I ⟨k,hk⟩
  have h₂ : ζ (σ₀ k) = 0 := pairedCovector_compact J e I ⟨_,P.conjugate_compact hk⟩
  change ζ (σ₀ (k+v)) = conj (ζ (k+v))
  rw [map_add,map_add,h₂,zero_add,map_add,h₁,zero_add]
  have h₃ : conj (ζ (σ₀ v)) = ζ v := by
    obtain ⟨w,hw⟩ := J.surjective ⟨v,hv⟩
    have hw' : u w = v := congrArg Subtype.val hw
    rw [← hw']
    exact LinearMap.congr_fun he w
  simpa using congrArg (starRingEnd ℂ) h₃

include hJ in
theorem pairedElement_real (y : Fin c → ℝ) :
    σ₀ (J (pairedElement e (fun i ↦ (y i : ℂ)))).val =
      (J (pairedElement e (fun i ↦ (y i : ℂ)))).val := by
  let u := P.p.subtype.comp J.toLinearMap
  change σ₀ (u (pairedElement e (fun i ↦ (y i : ℂ)))) = u _
  rw [pairedElement,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : σ₀ (u (Pi.basisFun ℂ _ (e i) ⊗ₜ[ℂ] Pi.basisFun ℂ _ i)) =
      u (Pi.basisFun ℂ _ (e i) ⊗ₜ[ℂ] Pi.basisFun ℂ _ i) := by
    have t := hJ (e i,i)
    rw [pairedBasis,Basis.tensorProduct_apply] at t
    exact t
  rw [map_smul,complexificationConjugation_smul,Complex.conj_ofReal,h]

end ClassicalFPP.SectionSeven.Axes
