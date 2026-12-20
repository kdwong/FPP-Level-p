import ClassicalFPP.SectionFourCentralSignDetectionTensor
import ClassicalFPP.SectionFourSignPieriIsotypic

/-! Nonvanishing of the mixed exterior functional on the detecting compact type. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b c d c' d' : ℕ}
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V₀" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "M₀" => symmetricMatrices (Fin n)
local notation "F₀" => E[c] ⊗[ℂ] E[d]
local notation "Y" => E[1 + a] ⊗[ℂ] E[1 + b]
local notation "Src" => (E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[b])
local notation "D₀" => TensorProduct.dualDistribEquiv ℂ M₀ F₀
local notation "N" => originalNativeSymplecticMatrixCoordinates n

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

private local instance sourceAddCommGroup : AddCommGroup Src := TensorProduct.addCommGroup

private theorem axisExteriorSingleton (B : Basis (Fin n) ℂ V₀) (i : Fin n) :
    exteriorPower.ιMulti ℂ 1 (fun _ ↦ B i) =
      B.exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard (Fin n) 1) := by
  apply (exteriorPower.oneEquiv ℂ V₀).injective
  rw [exteriorPower.oneEquiv_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.oneEquiv_ιMulti]
  have hi := ({i} : Finset (Fin n)).orderEmbOfFin_mem (by simp : ({i} : Finset (Fin n)).card = 1) 0
  exact congrArg B (Finset.mem_singleton.mp hi).symm

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The product of the moving trace functional and the complementary
tensor coordinate is nonzero on the full detecting isotypic component.
The moving axes are unchanged in the chosen exterior basis. -/
theorem centralSignExterior_movingFunctional_detected {F : Type}
    [AddCommGroup F] [Module ℂ F] (τ : TauCeti.Comodule ℂ A F)
    (r : RationalRepresentation A₀ M₀)
    (hr : ∀ (p : K₀) B, atPoint p.ofConv r B = dualSymmetricCongruence ((N).points p) B)
    (h1 : n = c' + (1 + b)) (h2 : n = d' + (1 + a)) (hba : b ≤ a)
    (h3 : n = a + d) (h4 : n = b + c)
    (f : F →ₗ[ℂ] (E[c'] ⊗[ℂ] E[d']))
    (hcol : f.rTensor A ∘ₗ τ.coact = (centralNativeExteriorTensorDetInverse n c' d').coact ∘ₗ f)
    (hw : centralExteriorHighestVector (show c' ≤ n by omega) ⊗ₜ[ℂ]
      centralExteriorHighestVector (show d' ≤ n by omega) ∈ f.range)
    (B : Basis (Fin n) ℂ V₀)
    (S : Set.powersetCard (Fin n) a) (T : Set.powersetCard (Fin n) b) (hTS : T.val ⊆ S.val)
    (U : Set.powersetCard (Fin n) c) (W : Set.powersetCard (Fin n) d)
    (hS : S.val = W.valᶜ) (hT : T.val = U.valᶜ)
    (D : Finset (Fin n)) (hB : ∀ i ∈ D, B i = Pi.basisFun ℂ (Fin n) i)
    (j : Fin n) (hj : j ∈ D) (hjS : j ∉ S.val) :
    let ρ : Representation ℂ K₀ (M₀ ⊗[ℂ] F₀) :=
      (pointRepresentation (B := A) r).tprod
        (pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n c d))
    let φ := D₀ (symmetricTraceDualEquiv (signMovingDiagonal id D) ⊗ₜ[ℂ]
      ((B.exteriorPower c).tensorProduct (B.exteriorPower d)).coord (U, W))
    ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ) ρ, φ x.val ≠ 0 := by
  intro ρ φ
  let gK : Group K₀ := inferInstance
  let mK : Monoid K₀ := gK.toDivInvMonoid.toMonoid
  let ρd := @Representation.dual ℂ K₀ (M₀ ⊗[ℂ] F₀) inferInstance gK
    inferInstance inferInstance ρ
  let κ : @Representation ℂ K₀ Y inferInstance mK inferInstance inferInstance :=
    pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n (1 + a) (1 + b))
  have h₁ : Module.finrank ℂ V₀ = a + d := by simpa using h3
  have h₂ : Module.finrank ℂ V₀ = b + c := by simpa using h4
  let u₁ : Set.powersetCard (Fin n) (a + d) :=
    ⟨Finset.univ, by simpa using h₁⟩
  let u₂ : Set.powersetCard (Fin n) (b + c) :=
    ⟨Finset.univ, by simpa using h₂⟩
  let ω := (B.exteriorPower (a + d)).coord u₁
  let η := (B.exteriorPower (b + c)).coord u₂
  have hω : ω ≠ 0 := by
    intro h
    simpa [ω] using LinearMap.congr_fun h (B.exteriorPower (a + d) u₁)
  have hη : η ≠ 0 := by
    intro h
    simpa [η] using LinearMap.congr_fun h (B.exteriorPower (b + c) u₂)
  let Q : Module.Dual ℂ (M₀ ⊗[ℂ] F₀) →ₗ[ℂ] Src :=
    centralSignDetectionTensorMap h₁ h₂ ω hω η hη
  let P : Src →ₗ[ℂ] Y := gradedSignPieri V₀ a b
  let R : Module.Dual ℂ (M₀ ⊗[ℂ] F₀) →ₗ[ℂ] Y := P.comp Q
  have hR (p : K₀) : R ∘ₗ ρd p = κ p ∘ₗ R := by
    apply LinearMap.ext
    intro z
    change P (Q (ρd p z)) = κ p (P (Q z))
    rw [show Q (ρd p z) = atPoint p.ofConv (centralNativeSignPieriSource n a b) (Q z)
      from centralSignDetectionTensorMap_intertwines h₁ h₂ ω hω η hη r hr p z]
    exact (atPoint_natural p.ofConv P (centralNativeSignPieri_colinear n a b) (Q z)).symm
  let L := @Representation.IntertwiningMap.mk ℂ K₀ (Module.Dual ℂ (M₀ ⊗[ℂ] F₀)) Y
    inferInstance mK inferInstance inferInstance inferInstance inferInstance ρd κ R hR
  obtain ⟨t, ht, htQ⟩ :=
    centralSignDetectionTensorMap_moving_value_in_basis h₁ h₂ ω hω η hη B S T U W hS hT id D hB
  have hL : let e (i : Fin n) := B.exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard (Fin n) 1)
      L φ = t • P (∑ i ∈ D, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ]
        (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T)) := by
    intro e
    let z := ∑ i ∈ D, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ]
      (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T)
    have hQ : Q φ = t • z := by
      simpa only [z, e, id_eq, axisExteriorSingleton] using htQ
    change P (Q φ) = t • P z
    exact (congrArg P hQ).trans (P.map_smul t z)
  exact @signPieri_detects_isotypic n a b c' d' F (M₀ ⊗[ℂ] F₀)
    inferInstance inferInstance inferInstance inferInstance inferInstance τ ρ L f hcol h1 h2 hba
    hw B S T hTS D j hj hjS (fun h ↦ hjS (hTS h)) φ t ht hL

end ClassicalFPP.SectionFour
