import ClassicalFPP.SectionFourSignNestedCoordinate
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.SectionFourOriginalCompactSemisimple

/-! Restriction of a detecting exterior coordinate to the lowest compact type. -/

noncomputable section

open Module Representation TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct MonoidAlgebra Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n a b : ℕ}
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V)
local notation "W" => E[a] ⊗[ℂ] E[b]
local notation "C" => centralNativeExteriorTensorDetInverse n a b

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) : AddCommGroup (E[i] ⊗[ℂ] E[j]) :=
  TensorProduct.addCommGroup

/-- A functional given by a product with a nested exterior coordinate
detects the same isotypic component on the embedded compact type.
The embedding is required to contain the highest exterior tensor. -/
theorem exteriorTensorDetInverse_nestedCoordinate_detects_on_embedding
    {U F M : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup M] [Module ℂ M]
    (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{0} A)
    (d : TauCeti.Comodule ℂ A U) (τ : Representation ℂ K₀ F) (ρ : Representation ℂ K₀ M)
    (J : U →ₗ[ℂ] W) (hJ : Function.Injective J)
    (hcol : J.rTensor A ∘ₗ d.coact = (C).coact ∘ₗ J)
    (ha : a ≤ n) (hba : b ≤ a)
    (hv : centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector (hba.trans ha) ∈ J.range)
    (B : Basis (Fin n) ℂ V) (S : Set.powersetCard (Fin n) a) (T : Set.powersetCard (Fin n) b)
    (hTS : T.val ⊆ S.val) (ψ : Module.Dual ℂ M) :
    let χ := ((B.exteriorPower a).tensorProduct (B.exteriorPower b)).coord (S, T)
    let Φ := TensorProduct.dualDistrib ℂ M W (ψ ⊗ₜ[ℂ] χ)
    let Φ₀ := TensorProduct.dualDistrib ℂ M U (ψ ⊗ₜ[ℂ] χ.comp J)
    (∃ w : isotypic (K := K₀) τ (ρ.tprod (pointRepresentation (B := A) (C))), Φ w.val ≠ 0) →
      ∃ u : isotypic (K := K₀) τ (ρ.tprod (pointRepresentation (B := A) d)), Φ₀ u.val ≠ 0 := by
  classical
  intro χ Φ Φ₀ h
  let σ : Representation ℂ K₀ W := pointRepresentation (B := A) (C)
  let δ : Representation ℂ K₀ U := pointRepresentation (B := A) d
  let i : δ.IntertwiningMap σ :=
    J.intertwiningMap_of_isIntertwiningMap _ _ (fun p x ↦ (atPoint_natural p.ofConv J hcol x).symm)
  let _ : IsSemisimpleModule ℂ[K₀] σ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (@finite_pointRepresentation_semisimple A W _ _ _ _ _ hA hred (C))
  let j := IntertwiningMap.equivLinearMapAsModule δ σ i
  have hj : Function.Injective j := hJ
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property (R := MonoidAlgebra ℂ K₀) j hj
    (LinearMap.id (R := MonoidAlgebra ℂ K₀) (M := δ.asModule))
  let p : σ.IntertwiningMap δ := (IntertwiningMap.equivLinearMapAsModule σ δ).symm q
  have hpi (u : U) : p (i u) = u := LinearMap.congr_fun hq u
  let R : W →ₗ[ℂ] W := (i.comp p).toLinearMap
  have hR (x : A →ₐ[ℂ] ℂ) (w : W) : R (atPoint x (C) w) = atPoint x (C) (R w) :=
    (i.comp p).isIntertwining _ _ (toConv x) w
  have hfix : R (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T) =
      B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T := by
    obtain ⟨u, hu⟩ := exteriorTensorDetInverse_nestedCoordinate_mem_range d ha hba B S T hTS
      J hcol hv
    change i u = _ at hu
    rw [← hu]
    change i (p (i u)) = i u
    rw [hpi]
  have hχ (w : W) : χ (J (p w)) = χ w :=
    LinearMap.congr_fun (exteriorTensorDetInverse_nestedCoordinate_comp_eq B S T hTS R hR hfix) w
  let Q := p.lTensor ρ
  have hΦ : Φ₀.comp Q.toLinearMap = Φ := by
    apply TensorProduct.ext'
    intro m w
    change Φ₀ (m ⊗ₜ[ℂ] p w) = Φ (m ⊗ₜ[ℂ] w)
    simp only [Φ, Φ₀, TensorProduct.dualDistrib_apply, LinearMap.comp_apply, hχ]
  obtain ⟨w, hw⟩ := h
  have hm := @isotypic_map_mem_of_intertwiner K₀ F (M ⊗[ℂ] W) (M ⊗[ℂ] U)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    τ (ρ.tprod σ) (ρ.tprod δ) Q w.val w.prop
  refine ⟨⟨Q w.val, hm⟩, ?_⟩
  change Φ₀ (Q w.val) ≠ 0
  exact (LinearMap.congr_fun hΦ w.val).trans_ne hw

/-- The lowest compact type in the sign normal form is realized by
the two primal exterior columns, with their inverse determinant twist. -/
theorem signLowestType_complementaryColumns {m s j k : ℕ}
    (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1)))
    (hδ : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (m + 1) (fun i ↦
        ((if i.val < s + j then 1 else if i.val < s + j + k then 0 else -1 : ℤ) : ℂ))))
    (hlen : m + 1 = 2 * s + j + k) :
    let c := s + j + k
    let d := s + j
    letI := δ.action
    letI := centralNativeExteriorTensorDetInverse (m + 1) c d
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)) (Fin δ.dim → ℂ)
      ((⋀[ℂ]^c (Fin (m + 1) → ℂ)) ⊗[ℂ] (⋀[ℂ]^d (Fin (m + 1) → ℂ))),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧
        f v = centralExteriorHighestVector (show c ≤ m + 1 by dsimp [c]; omega) ⊗ₜ[ℂ]
          centralExteriorHighestVector (show d ≤ m + 1 by dsimp [d]; omega) := by
  dsimp only
  apply original_compact_exterior_tensor_detInverse_highest_embedding _ _ δ
  simpa only [exteriorColumnWeight_sub_det] using hδ

end ClassicalFPP.SectionFour
