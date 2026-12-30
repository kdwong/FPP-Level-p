import ClassicalFPP.SectionEightSplitEvaluation
import ClassicalFPP.SectionEightRationalAreas

/-! Compact equivariance extends the plane coefficients at the identity
to the action on the entire twisted exterior square. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionFour

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ P.preservesBracket) Z
local notation "b" => N.parameterEvaluation P.preservesBracket χ Z
open Langlands.HarishChandra Representation Areas ABPTV

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

local notation "I" => Fin (k+1)

include T in
theorem ordinary_action
    (hd : n = 2*(k+1) + δ) (hδ : δ ≤ 1)
    (hp : N.parabolicData.parabolic = C.splitParabolic hd)
    (hn : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace (C.splitElement hd))
    (ξ : I → ℝ) (t ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hz : ∀ j ha, Z.action (N.parabolicData.projection ⟨C.splitAxis hd j,ha⟩) = 0)
    (hχ : ∀ j ha, χ.differential ⟨C.splitAxis hd j,ha⟩ = 2*(ξ j:ℂ))
    (s : (S).V) (b₀ : Z.V →ₗ[ℂ] ℂ) (hb : b₀ ((b) s) = 1)
    (hs : ∀ j, (S).action ((C.splitCoroot hd j : P.k) : 𝔤) s = (2*(t:ℂ)) • s)
    (ψ : R.K → ℂ) (hψ : ∀ a, (S).compactAction a s = ψ a • s)
    (X : V →ₗ[ℂ] 𝔤) (hX : ∀ a v, X (R.action c a v) = ψ a • R.pair.adjoint a (X v))
    (e : V ≃ₗ[ℂ] alternating (Index (k+1) δ))
    (he : ∀ j, X (e.symm (basic (axis j 0) (axis j 1))) =
      if ε = 1 then C.splitPositive hd j else C.splitNegative hd j)
    (hS : (S).IsHarishChandra)
    (hrec :
      letI := c
      letI := (S).coaction
      ∃ F : (I → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) V (S).V,
        ∀ y v, b₀ ((b) (F y v)) = areaDual δ y (e v)) :
    let M : HC.{0} R.pair := ⟨(S),(S).isHC_iff.mpr hS⟩
    ∃ F : (I → ℂ) ≃ₗ[ℂ] (R.action c).IntertwiningMap M.obj.compactAction,
      (∀ y j, b₀ ((b) (F y (e.symm (basic (axis j 0) (axis j 1))))) = y j) ∧
      ∀ v, M.obj.lieAction (X v) s =
        areaMap (planeMaps F) (planeCoefficients (1/2 + δ + ε*t) ξ) v := by
  intro M
  letI := c
  letI := (S).coaction
  obtain ⟨F,hF⟩ := hrec
  obtain ⟨G,hG⟩ := rational_area_equiv R M c (b₀.comp (b)) e F hF
  let w (i : I) := e.symm (basic (axis i 0) (axis i 1))
  refine ⟨G,hG,action_eq_areaMap (M := M) G (b₀.comp (b)) w hG s ψ hψ X hX _ ?_⟩
  intro j
  change b₀ ((b) ((S).action (X (e.symm (basic (axis j 0) (axis j 1)))) s)) = _
  rw [he]
  exact T.coefficient_at_axis N χ Z hd hδ hp hn ξ t ε hε s b₀ hb j (hz j) (hχ j) (hs j)

end ClassicalFPP.SectionEight.DiagonalChamber
