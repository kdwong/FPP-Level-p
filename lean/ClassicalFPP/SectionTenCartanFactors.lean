import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.ComplexifiedFixedAlgebra
import ClassicalFPP.SectionTenProductGrading

/-! A product decomposition compatible with the two Cartan involutions. -/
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
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


/-- A decomposition of the complexified Lie algebra which intertwines
the Cartan involutions and identifies the imaginary compact subspaces. -/
structure RealFactors (R : CartanPair U n) (P : CartanPair A g) (S : CartanPair B h) where
  e : (N) ≃ₗ⁅ℂ⁆ ((L) × (M))
  theta : ∀ z, e (R.theta.toLinearMap.baseChange ℂ z) =
    (P.theta.toLinearMap.baseChange ℂ (e z).1,S.theta.toLinearMap.baseChange ℂ (e z).2)
  imag : ∀ (x : P.kReal) (y : S.kReal), ∃ z : R.kReal, e (Complex.I ⊗ₜ[ℝ] z.val) =
    (Complex.I ⊗ₜ[ℝ] x.val,Complex.I ⊗ₜ[ℝ] y.val)

namespace RealFactors
variable (F : RealFactors R P S)

/-- The canonical decomposition for the original Cartan pair. -/
def original (P : CartanPair A g) (S : CartanPair B h) :
    RealFactors (productCartanPair P S) P S where
  e := productComplexificationLieEquiv g h
  theta z := by
    induction z using TensorProduct.induction_on with
    | zero => simp; rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]; simp
    | tmul a u =>
      rcases u with ⟨x,y⟩
      rfl
  imag x y := by
    refine ⟨⟨(x.val,y.val),?_⟩,rfl⟩
    apply (mem_fixedLieSubalgebra _ _).mpr
    exact Prod.ext ((mem_fixedLieSubalgebra _ _).mp x.property)
      ((mem_fixedLieSubalgebra _ _).mp y.property)

/-- Interchange of the roles of the factors. -/
def swap : RealFactors R S P where
  e := F.e.trans
    { __ := LinearEquiv.prodComm ℂ (L) (M)
      map_lie' := fun {_ _} ↦ rfl }
  theta z := congrArg Prod.swap (F.theta z)
  imag y x := by
    obtain ⟨z,hz⟩ := F.imag x y
    exact ⟨z,congrArg Prod.swap hz⟩

theorem compact_iff (x : N) : x ∈ R.k ↔ (F.e x).1 ∈ P.k ∧ (F.e x).2 ∈ S.k := by
  rw [SectionFour.complexified_fixed_iff R.theta R.isCartan.1,
    SectionFour.complexified_fixed_iff P.theta P.isCartan.1,
    SectionFour.complexified_fixed_iff S.theta S.isCartan.1]
  change R.theta.toLinearMap.baseChange ℂ x = x ↔ _
  constructor
  · intro hx
    have h := (F.theta x).symm.trans (congrArg F.e hx)
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  rintro ⟨h₁,h₂⟩
  exact F.e.injective ((F.theta x).trans (Prod.ext h₁ h₂))

end RealFactors
end ClassicalFPP.SectionTen
