import ClassicalFPP.SectionTenPairSubalgebras
import ClassicalFPP.SectionTenFullPair
import ClassicalFPP.SectionTenParabolicFactors

/-! The Levi and parabolic pairs in a direct sum with an unchanged summand. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [R.pairCoordinates.Presentation] {P : CartanPair A g} [P.pairCoordinates.Presentation] {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule
open RationalCoinduction
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  {F : RealFactors R P S} {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]
  {Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))} [Q'.ambientPair.Presentation]

local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "p₂" => (⊤ : LieSubalgebra ℂ (M))
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S.pairCoordinates)
local notation "Tl" => productPairCoordinates Q.leviPair S.pairCoordinates
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J)

namespace ParabolicFactors
variable (a : ParabolicFactors F Q Q') (u : Identifies (A := ℂ ⊗[ℝ] (I ⊗[ℝ] B)) (B := ℂ ⊗[ℝ] (I ⊗[ℝ] B))
    (productPairCoordinates Q.ambientPair S.pairCoordinates) Q'.ambientPair
    (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) F.e)


include u in
/-- Restrict the given equivalence of ambient pairs to the Levi subalgebra. -/
theorem levi_pair : Identifies (A := J) (B := J) (Tl) Q'.leviPair (ιJ) a.leviEquiv := by
  have i := OverIdentity.of_coaction (A := ℂ ⊗[ℝ] I) Q.leviPair Q.ambientPair Q.l.incl Q.levi_inclusion Q.levi_adjoint
  have i' := OverIdentity.of_coaction (A := J) Q'.leviPair Q'.ambientPair Q'.l.incl Q'.levi_inclusion
    Q'.levi_adjoint
  exact u.subpair (i.prod (OverIdentity.id (A := ℂ ⊗[ℝ] B) S.pairCoordinates)) i'
    (fun {_ _} he ↦ by
      have e₁ := congrArg Prod.fst he
      have e₂ := congrArg Prod.snd he
      exact Prod.ext (Subtype.ext e₁) e₂)
    (fun _ ↦ rfl)

def addTop (V W : Type) [LieRing V] [LieAlgebra ℂ V] [LieRing W] [LieAlgebra ℂ W] :
    (V × W) ≃ₗ⁅ℂ⁆ (V × (⊤ : LieSubalgebra ℂ W)) where
  toFun x := (x.1,⟨x.2,trivial⟩)
  invFun x := (x.1,x.2.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} ↦ rfl

/-- The extended parabolic with its actual inclusion in the direct sum. -/
def parabolicImage : Q'.q ≃ₗ⁅ℂ⁆ (pq) :=
  (a.parabolicEquiv.trans (addTop Q.q (M))).trans (productParabolicEquiv Q.q (p₂))

theorem image_inclusion (x : Q'.q) :
    F.e (Q'.q.incl x) = (pq).incl (a.parabolicImage x) := rfl

include u in
theorem parabolic_pair : Identifies (A := J) (B := J) (Tp) Q'.parabolicPair (ιJ) a.parabolicImage := by
  have i := OverIdentity.of_coaction (A := ℂ ⊗[ℝ] I) Q.parabolicPair Q.ambientPair Q.q.incl
    Q.parabolic_inclusion Q.parabolic_adjoint
  have i' := OverIdentity.of_coaction (A := J) Q'.parabolicPair Q'.ambientPair Q'.q.incl
    Q'.parabolic_inclusion Q'.parabolic_adjoint
  have k := OverIdentity.of_coaction (A := ℂ ⊗[ℝ] B) (wholePair S.pairCoordinates) S.pairCoordinates (p₂).incl
    (whole_inclusion S.pairCoordinates) (whole_adjoint S.pairCoordinates)
  exact u.subpair (OverIdentity.parabolic Q.q (p₂) i k) i' Subtype.val_injective
    a.image_inclusion

end ParabolicFactors
end ClassicalFPP.SectionTen
