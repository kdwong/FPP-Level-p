import ClassicalFPP.SectionFourSignPieriIsotypic
import ClassicalFPP.SectionFourZeroSignDetectionTensor

/-! Detection for the sign coordinate of the minimal principal series. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a k : ℕ}
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V₀" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "B₀" => Pi.basisFun ℂ (Fin n)
local notation "M₀" => symmetricMatrices (Fin n)
local notation "Y" => E[1 + a] ⊗[ℂ] E[1]
local notation "Src" => (E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[0])
local notation "D₀" => TensorProduct.dualDistribEquiv ℂ M₀ E[k]
local notation "N" => originalNativeSymplecticMatrixCoordinates n

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((B₀).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

private local instance sourceAddCommGroup : AddCommGroup Src := TensorProduct.addCommGroup

private theorem axisExteriorSingleton (i : Fin n) :
    exteriorPower.ιMulti ℂ 1 (fun _ ↦ B₀ i) =
      (B₀).exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard (Fin n) 1) := by
  apply (exteriorPower.oneEquiv ℂ V₀).injective
  rw [exteriorPower.oneEquiv_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.oneEquiv_ιMulti]
  have hi := ({i} : Finset (Fin n)).orderEmbOfFin_mem (by simp : ({i} : Finset (Fin n)).card = 1) 0
  exact congrArg B₀ (Finset.mem_singleton.mp hi).symm

private theorem zeroExteriorEmpty :
    (exteriorPower.zeroEquiv ℂ V₀).symm 1 =
      (B₀).exteriorPower 0 (⟨∅, rfl⟩ : Set.powersetCard (Fin n) 0) := by
  apply (exteriorPower.zeroEquiv ℂ V₀).injective
  rw [LinearEquiv.apply_symm_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.zeroEquiv_ιMulti]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The product of the moving trace functional and the prescribed
sign coordinate is nonzero on the full detecting isotypic space. -/
theorem zeroSignExterior_movingFunctional_detected {F : Type}
    [AddCommGroup F] [Module ℂ F] {c d : ℕ}
    (τ : TauCeti.Comodule ℂ A F) (r : RationalRepresentation A₀ M₀)
    (hr : ∀ (p : K₀) B, atPoint p.ofConv r B = dualSymmetricCongruence ((N).points p) B)
    (h1 : n = c + 1) (h2 : n = d + (1 + a)) (hm : Module.finrank ℂ V₀ = a + k)
    (f : F →ₗ[ℂ] E[c] ⊗[ℂ] E[d])
    (hcol : f.rTensor A ∘ₗ τ.coact = (centralNativeExteriorTensorDetInverse n c d).coact ∘ₗ f)
    (hw : centralExteriorHighestVector (show c ≤ n by omega) ⊗ₜ[ℂ]
      centralExteriorHighestVector (show d ≤ n by omega) ∈ f.range)
    (ω : Module.Dual ℂ E[a + k]) (hω : ω ≠ 0)
    (S : Set.powersetCard (Fin n) k) (T : Set.powersetCard (Fin n) a)
    (hT : T.val = S.valᶜ) (J : Finset (Fin n)) (j : Fin n) (hj : j ∈ J) (hjS : j ∈ S.val) :
    let ρ : Representation ℂ K₀ (M₀ ⊗[ℂ] E[k]) :=
      (pointRepresentation (B := A) r).tprod (pointRepresentation (B := A) (centralNativeCompactExterior n k))
    let φ := D₀ (symmetricTraceDualEquiv (signMovingDiagonal id J) ⊗ₜ[ℂ] ((B₀).exteriorPower k).coord S)
    ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ) ρ, φ x.val ≠ 0 := by
  intro ρ φ
  let gK : Group K₀ := inferInstance
  let mK : Monoid K₀ := gK.toDivInvMonoid.toMonoid
  let ρd := @Representation.dual ℂ K₀ (M₀ ⊗[ℂ] E[k]) inferInstance gK
    inferInstance inferInstance ρ
  let κ : @Representation ℂ K₀ Y inferInstance mK inferInstance inferInstance :=
    pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n (1 + a) 1)
  let Q : Module.Dual ℂ (M₀ ⊗[ℂ] E[k]) →ₗ[ℂ] Src := zeroSignDetectionTensorMap hm ω hω
  let P : Src →ₗ[ℂ] Y := gradedSignPieri V₀ a 0
  have hQ (p : K₀) (z : Module.Dual ℂ (M₀ ⊗[ℂ] E[k])) :
      Q (ρd p z) = atPoint p.ofConv (centralNativeSignPieriSource n a 0) (Q z) :=
    @zeroSignDetectionTensorMap_intertwines n a k hm ω hω r hr p z
  have hP (p : K₀) (z : Src) :
      P (atPoint p.ofConv (centralNativeSignPieriSource n a 0) z) = κ p (P z) :=
    (atPoint_natural p.ofConv P (centralNativeSignPieri_colinear n a 0) z).symm
  let R : Module.Dual ℂ (M₀ ⊗[ℂ] E[k]) →ₗ[ℂ] Y := P.comp Q
  have hR (p : K₀) : R ∘ₗ ρd p = κ p ∘ₗ R := by
    apply LinearMap.ext
    intro z
    change P (Q (ρd p z)) = κ p (P (Q z))
    exact (congrArg P (hQ p z)).trans (hP p (Q z))
  let L := @Representation.IntertwiningMap.mk ℂ K₀ (Module.Dual ℂ (M₀ ⊗[ℂ] E[k])) Y
    inferInstance mK inferInstance inferInstance inferInstance inferInstance ρd κ R hR
  let T₀ : Set.powersetCard (Fin n) 0 := ⟨∅, rfl⟩
  have hmem : j ∉ T.val := by simpa [hT] using hjS
  obtain ⟨t, ht, he⟩ := zeroSignDetectionTensorMap_moving_value hm ω hω S T hT id J
  have hL : let e (i : Fin n) := (B₀).exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard (Fin n) 1)
      L φ = t • P (∑ i ∈ J, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ]
        ((B₀).exteriorPower a T ⊗ₜ[ℂ] (B₀).exteriorPower 0 T₀)) := by
    intro e
    let z := ∑ i ∈ J, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ] ((B₀).exteriorPower a T ⊗ₜ[ℂ] (B₀).exteriorPower 0 T₀)
    have hQ : Q φ = t • z := by
      simpa only [z, e, id_eq, axisExteriorSingleton, zeroExteriorEmpty] using he
    change P (Q φ) = t • P z
    exact (congrArg P hQ).trans (P.map_smul t z)
  exact @signPieri_detects_isotypic n a 0 c d F (M₀ ⊗[ℂ] E[k])
    inferInstance inferInstance inferInstance inferInstance inferInstance τ ρ L f hcol h1 h2 (Nat.zero_le a)
    hw B₀ T T₀ (Finset.empty_subset _) J j hj hmem (Finset.notMem_empty j) φ t ht hL

end ClassicalFPP.SectionFour
