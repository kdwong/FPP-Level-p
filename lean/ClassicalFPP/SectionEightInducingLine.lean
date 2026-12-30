import ClassicalFPP.SectionEightInducingCharacter
import ClassicalFPP.OrdinaryInducingLine

/-! A fixed Levi line for the whole family of split parameters. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

variable {B l ι : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [P.pairCoordinates.Presentation] {L₀ : GKCoordinates B l} [L₀.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L₀)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (p : ι → B →ₐ[ℂ] ℂ) (hs : SeparatingPointFamily p)
  (hfix : ∀ i, atPoint ((p i).comp N.parabolicData.compact.coordinate.toAlgHom) P.adjoint
     (C.splitElement hd) = C.splitElement hd)
open Langlands.LinearAlgebraicGroups
variable (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))

local notation "N₀" => N.parabolicData
local notation "Q" => N.parabolicData.parabolic
local notation "Λ" => N.parabolicData.compact.coordinate

include T hδ hA hK hp hs hfix hη in
theorem exists_star_line
    (hH : H ∈ Q)
    (hr : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace H)
    (hsur : Function.Surjective N.parabolicData.projection) :
    ∃ γ : PairCharacter L₀, (γ.value : B) = Λ (η : ℂ ⊗[ℝ] A) ∧
      ∀ x : I → ℝ, ∀ Y : Q,
        N.lineExponent γ.line γ.coordinate
          (C.splitCharacter hd (fun i ↦ (x i:ℂ)) N₀ p hA hK hp hs hfix) Y =
        splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd t Y.val := by
  let α := C.parabolicCharacter hd N₀ p η T hδ t (fun _ ↦ 0) hp hA hK hs hfix hη
  obtain ⟨γ,hγ,hdiff⟩ := N.exists_inducing_line ⟨_,hH⟩ hr hsur α
  refine ⟨γ,?_,fun y Y ↦ ?_⟩
  · rw [hγ]
    rfl
  rw [OrdinaryInduction.NormalizedData.lineExponent,hdiff]
  exact C.differentialOn_add hd T hδ t y hp Y

end ClassicalFPP.SectionEight.StarCoordinates
