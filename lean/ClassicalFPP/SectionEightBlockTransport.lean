import AlgebraicFPP.CharacterBlockTransport
import ClassicalFPP.SectionEightBlockPairing
import ClassicalFPP.SectionEightCharacterAction
import ClassicalFPP.SectionEightWallHeights

/-! Normalization on the required subspaces of area forms. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation} {X Y : HC.{0} R.pair}
  (F : CharacterCoefficient R X) (b : Module.Dual ℂ Y.obj.V)
  (hsep : ∀ x y, (∀ k, b (Y.obj.compactAction k x) = b (Y.obj.compactAction k y)) → x = y)
  (f : X ⟶ Y) {I : Type} (κ : I → R.K)
  (hf : ∀ x, (∀ i, F.value (X.obj.compactAction (κ i) x) = F.character (κ i) * F.value x) →
    b (GK.linear f.hom x) = F.value x)

local notation "J₁" => Fin (r+1)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    F.character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : ((Fin (r+1)) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap X.obj.compactAction)
  (W : ((Fin (r+1)) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap Y.obj.compactAction)
  (hu : ∀ z v, F.value (U z v) = areaDual δ z (e v))
  (hw : ∀ z v, b (W z v) = areaDual δ z (e v))

include hA hK hsep hf hs he hu hw

theorem transport_areas (d : J₁ → ℝ) (hd₀ : ∀ j, 0 ≤ d j)
    (hfix : ∀ i, R.pair.adjoint (κ i) (C.blockElement hd d) = C.blockElement hd d)
    (y : J₁ → ℝ) (hy : ∀ i j, d i = d j → y i = y j) (hz : ∀ i, d i = 0 → y i = 0)
    (v : V) :
    GK.linear f.hom (areaMap (planeMaps U) y v) = areaMap (planeMaps W) y v := by
  rw [areaMap_planeMaps,areaMap_planeMaps]
  refine F.transport_compact b hsep f κ hf _ _ (fun w ↦ by rw [hu,hw]) ?_ v
  intro i w
  rw [hu,hu]
  have ha : atPoint (R.point (κ i)) P.adjoint = R.pair.adjoint (κ i) := R.adjoint _
  refine C.block_areaDual hd d hd₀ (fun j ↦ (y j:ℂ))
    (fun j k h ↦ congrArg Complex.ofReal (hy j k h))
    (fun j h ↦ by rw [hz j h,Complex.ofReal_zero]) hA hK (R.point (κ i))
    (by rw [ha,hfix]) ε hs _ _ _ ?_
  rw [ha,he]

/-- An adjacent exchange fixes the sum of the two active areas and
each of the other areas separately. -/
theorem transport_exchange (i : Fin r)
    (hfix : ∀ a, R.pair.adjoint (κ a) (C.blockElement hd (exchangeHeight i)) =
      C.blockElement hd (exchangeHeight i))
    (y : J₁ → ℝ) (hy : y i.castSucc = y i.succ) (v : V) :
    GK.linear f.hom (areaMap (planeMaps U) y v) = areaMap (planeMaps W) y v :=
  C.transport_areas hd hA hK F b hsep f κ hf ε hs e he U W hu hw
    (exchangeHeight i) (fun j ↦ (exchangeHeight_pos i j).le) hfix y
    (constant_on_exchange i y hy) (fun j h ↦ ((exchangeHeight_pos i j).ne' h).elim) v

/-- A change of the last sign fixes every area outside the terminal block. -/
theorem transport_terminal
    (hfix : ∀ a, R.pair.adjoint (κ a) (C.blockElement hd terminalHeight) =
      C.blockElement hd terminalHeight)
    (y : J₁ → ℝ) (hy : y (Fin.last r) = 0) (v : V) :
    GK.linear f.hom (areaMap (planeMaps U) y v) = areaMap (planeMaps W) y v :=
  C.transport_areas hd hA hK F b hsep f κ hf ε hs e he U W hu hw
    terminalHeight terminalHeight_nonneg hfix y
    (fun _ _ h ↦ congrArg y (terminalHeight_injective h))
    (fun j h ↦ by rw [(terminalHeight_zero j).mp h,hy]) v

end ClassicalFPP.SectionEight.StarCoordinates
