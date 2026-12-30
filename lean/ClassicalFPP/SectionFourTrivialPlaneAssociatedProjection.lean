import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialPlaneAssociatedAction
import ClassicalFPP.SectionFourTrivialActualPlaneWallDifferential

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 3 ⊕ I ≃ Fin n) (ε : Fin n → Bool)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (c : Lemma47SplitBlock R j b → ℝ) (hc : ∀ i, 0 < c i) (hi : Function.Injective c)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "J₀" => Lemma47SplitBlock R j b
local notation "x" => lemma47SplitAxis I₀ f c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "L" a => lemma47SplitLeviPair a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation:max "parabolic" a:arg => lemma47OriginalSplitParabolicLie n a
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" a => lemma47SplitCompactComplexRestriction a
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation "σ" => exchangeSignedAxes ε
local notation "ax" i:arg => e (Sum.inl i)
local notation:max "axisPos" i:arg => σ (Sum.inl (ax i))
local notation "lo" => (fun i j : Fin 3 ↦ i = 2 ∧ j ≠ 2)
local notation "up" => (fun i j : Fin 3 ↦ j = 2 ∧ i ≠ 2)
local notation:max "Root" S:arg i:arg j:arg => (∃ p q : Fin 3, S p q ∧
  ((i = .inl (ax p) ∧ j = .inl (ax q)) ∨ (i = .inr (ax q) ∧ j = .inr (ax p))))

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (p₀ : Fin R) (ℓ₀ : Fin j ⊕ Fin b) (sₚ sₗ : Bool)
    (haxes : ∀ i : Fin 2, e (.inl i.castSucc) = f (.inr ⟨.inl p₀, i⟩))
    (haxℓ : e (.inl 2) = f (.inr ⟨.inr ℓ₀, 0⟩))
    (hsₚ : ∀ i : Fin 2, ε (e (.inl i.castSucc)) = sₚ)
    (hsₗ : ε (e (.inl 2)) = sₗ)

variable {a y : Fin n → ℝ}
    (hpart : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a v ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) u =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) v)
    (ν : Lemma47SplitBlock R j b → ℂ)

local notation "νₚ" => (if sₚ then -ν (Sum.inl p₀) else ν (Sum.inl p₀))
local notation "νₗ" => (if sₗ then -ν (Sum.inr ℓ₀) else ν (Sum.inr ℓ₀))

include hc hi hpart haxes hsₚ haxℓ hsₗ in
/-- The signed parameters are the coefficients of the plane trace and
line entry in the fine determinant differential. -/
theorem lemma47AssociatedPlaneWall_parameterDifferential (Y : Mat) (hY : J Y ∈ parabolic a) :
    (lemma47AssociatedDeterminantParameters f a ν).differential ⟨J Y,hY⟩ =
      νₚ * (Y 0 0 + Y 1 1) + νₗ * Y 2 2 := by
  rw [signedExchange_associatedDetParameter e ε x f c ν a Y hY rfl hpart]
  rw [Fin.sum_univ_three]
  have hplane (i : Fin 2) :
      (∑ j, ((if w x (axisPos i.castSucc) = c j then ν j else 0) -
        (if -w x (axisPos i.castSucc) = c j then ν j else 0))) = νₚ := by
    rw [associatedPlaneWall_grade_plane e ε f c p₀ sₚ haxes hsₚ i]
    exact signedDeterminantFibreSum c hc hi ν (.inl p₀) sₚ
  have hline :
      (∑ j, ((if w x (axisPos 2) = c j then ν j else 0) -
        (if -w x (axisPos 2) = c j then ν j else 0))) = νₗ := by
    rw [associatedPlaneWall_grade_line e ε f c ℓ₀ sₗ haxℓ hsₗ]
    exact signedDeterminantFibreSum c hc hi ν (.inr ℓ₀) sₗ
  have h₀ := hplane 0
  have h₁ := hplane 1
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) by decide] at h₀
  rw [show (1 : Fin 2).castSucc = (1 : Fin 3) by decide] at h₁
  rw [h₀, h₁, hline]
  ring

variable (φ : (B y) →ₐc[ℂ] (B a)) (hφ : φ.comp (r y) = r a) (hBa : AlgebraicPointsSeparate (B a))
    (hya : ∀ i j : Fin n ⊕ Fin n, w y i < w y j → w a i < w a j)
    (hwallgrade : ∀ i j : Fin 3, w y (axisPos i) = w y (axisPos j))

local notation "N" => lemma47SplitWallNormalizedData a y φ hφ hBa hya
local notation "D" => ((parabolic a).comap (l y).incl)
local notation "χ" => (lemma47AssociatedDeterminantParameters f a ν).pullbackAlong
    (lemma47SplitWallParabolicInclusion a y) (lemma47SplitWallParabolicInclusion_tangent a y φ hφ hBa)
    (lemma47SplitWallParabolicInclusion_adjoint a y φ hφ hBa)
local notation "j₀" => lemma47PlaneLineWallLie e ε y hwallgrade
local notation "jₚ" => associatedPlaneWall_fineLeviInclusion e ε f c p₀ sₚ haxes hsₚ
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

variable (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (Z : Representations (lemma47SplitLeviPair a))

local notation "Z₀" => lemma47SplitInducingCoefficient f c hc hi aNorm k hk H
local notation "Std" => ((N).parameterFunctor χ hL).obj Z
local notation "ev" => (N).parameterEvaluation hL χ Z

variable
    (E : (lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).V ≃ₗ[ℂ] Z.V)
    (hE : ∀ X v,
      E ((lemma47SplitInducingCoefficient f c hc hi aNorm k hk H).action
        (samePartitionLeviHom (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f c) a hpart X) v) =
        Z.action X (E v))

/-- The plane action on the associated inducing coefficient. -/
def associatedPlaneWallTransportedAction :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
  (E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp ((Z₀).action.comp jₚ)

local notation "d" => associatedPlaneWallTransportedAction
    e ε f c hc hi p₀ sₚ haxes hsₚ aNorm k hk H Z E

set_option maxHeartbeats 600000 in
include haxes haxℓ hsₚ hsₗ in
/-- The derived action in the transported coefficient gives the same
normalization as its extension from the traceless plane. Its small
circle weights are those of the prescribed discrete-series plane. -/
theorem lemma47AssociatedPlaneWall_coefficientCircle :
    let a := (d).comp planeLie.incl
    letI := LieRingModule.compLieHom Z.V a
    letI := LieModule.compLieHom Z.V a
    (planeUntwistedAction («D» := Z.V) = d) ∧ PlaneFibreSmallWeights («D» := Z.V) (k p₀) := by
  intro a
  letI : LieRingModule planeLie Z.V := LieRingModule.compLieHom Z.V a
  letI : LieModule ℂ planeLie Z.V := LieModule.compLieHom Z.V a
  constructor
  · apply LieHom.ext
    intro Y
    change (E.conjAlgEquiv ℂ) ((Z₀).action (jₚ (planeTracelessProjection Y).val)) =
      (E.conjAlgEquiv ℂ) ((Z₀).action (jₚ Y))
    rw [lemma47AssociatedPlaneWall_coefficientAction_traceless e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ aNorm k hk H]
  · intro q hlo hhi hplus hminus v hv
    let a₀ := ((Z₀).action.comp jₚ).comp planeLie.incl
    letI := LieRingModule.compLieHom (Z₀).V a₀
    letI := LieModule.compLieHom (Z₀).V a₀
    have h := lemma47AssociatedPlaneWall_smallWeights e ε f c hc hi p₀ ℓ₀ sₚ sₗ
      haxes haxℓ hsₚ hsₗ aNorm k hk H
    have he : a₀ planeH (E.symm v) = (q : ℂ) • E.symm v := by
      apply E.injective
      have hsmul : E ((q : ℂ) • E.symm v) = (q : ℂ) • v :=
        (E.map_smul (q : ℂ) (E.symm v)).trans
          (congrArg (fun z : Z.V ↦ (q : ℂ) • z) (E.apply_symm_apply v))
      change d planeH.val v = E ((q : ℂ) • E.symm v)
      exact hv.trans hsmul.symm
    have hz := h q hlo hhi hplus hminus (E.symm v) he
    exact (E.apply_symm_apply v).symm.trans ((congrArg E hz).trans (map_zero E))

private theorem eq_conjugate_of_intertwining
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (F : U ≃ₗ[ℂ] V) (a : Module.End ℂ U) (b : Module.End ℂ V)
    (h : ∀ v, F (a v) = b (F v)) : b = F.conjAlgEquiv ℂ a := by
  apply LinearMap.ext
  intro v
  change b v = F (a (F.symm v))
  exact (congrArg b (F.apply_symm_apply v)).symm.trans (h (F.symm v)).symm

set_option maxHeartbeats 300000 in
set_option diagnostics true in
set_option backward.isDefEq.respectTransparency.types true in
include haxes haxℓ hsₚ hsₗ hE in
/-- Projection to the associated Levi induces the transported plane
action on the inducing coefficient. -/
theorem associatedPlaneWall_projection_action (Y : Mat) (X : parabolic a)
    (hX : X.val = J Y) :
    Z.action (lemma47OriginalSplitLeviProjection n a X) =
      d (Y.submatrix Fin.castSucc Fin.castSucc) := by
  let p := lemma47OriginalSplitLeviProjection n a
  let q := samePartitionLeviHom x a hpart
  let ρ₀ := (Z₀).action
  let Y₀ := Y.submatrix Fin.castSucc Fin.castSucc
  have hY : J Y ∈ parabolic a := hX ▸ X.property
  have he : X = ⟨J Y,hY⟩ := Subtype.ext hX
  have hp : ρ₀ (q (p X)) = ρ₀ (jₚ Y₀) :=
    (congrArg (fun X₁ : parabolic a ↦ ρ₀ (q (p X₁))) he).trans
      (lemma47AssociatedPlaneWall_coefficientAction e ε f c hc hi p₀ ℓ₀ sₚ sₗ
        haxes haxℓ hsₚ hsₗ aNorm k hk H hpart Y hY)
  exact eq_conjugate_of_intertwining E (ρ₀ (jₚ Y₀)) (Z.action (p X)) (fun v ↦
    (congrArg (fun M : Module.End ℂ (Z₀).V ↦ E (M v)) hp.symm).trans (hE (p X) v))

end ClassicalFPP.SectionFour
