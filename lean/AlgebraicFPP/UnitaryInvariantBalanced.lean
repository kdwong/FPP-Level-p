import AlgebraicFPP.UnitaryNeighborMap
import AlgebraicFPP.UnitaryDefiniteConjugation

/-! The invariant Hermitian form on a submodule of an ordinary unitary block series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {b : Fin d.length → Bool} {s : ℂ}
  {Z : Representations.{0} Q.leviPair}
  {B' l : Type} [CommRing B'] [HopfAlgebra ℂ B'] [LieRing l] [LieAlgebra ℂ l]
  {P' : GKCoordinates B' l} [P'.Presentation] {X : Representations.{0} P'}
  {Γ : PairConjugation P'}

private theorem real_symm (H : X.InvariantHermitianForm Γ) (u v : X.V) :
    (H.toForm u v).re = (H.toForm v u).re := by
  have he := congrArg Complex.re (H.hermitian.eq u v)
  simpa only [Complex.conj_re] using he

/-- The real symmetric form used in the trace calculation. -/
def realForm [Module ℝ X.V] [IsScalarTower ℝ ℂ X.V] (H : X.InvariantHermitianForm Γ) :
    X.V →ₗ[ℝ] X.V →ₗ[ℝ] ℝ where
  toFun v := realPart (H.toForm v)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change (H.toForm (u + v) w).re = (H.toForm u w).re + (H.toForm v w).re
    rw [map_add,LinearMap.add_apply,Complex.add_re]
  map_smul' a v := by
    apply LinearMap.ext
    intro w
    change (H.toForm (a • v) w).re = a * (H.toForm v w).re
    rw [real_symm H _ w,real_symm H v w]
    exact (realPart (H.toForm w)).map_smul a v

theorem invariant_balanced_negative (hd : d.IsValid)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    {i : Fin (r)} (hi : BalancedTrace.Boundary (d.block k).exponent i)
    (hs : s*s = 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2 - (a : ℂ))
    (hZ : Q.IsPrincipalSeries Z) (j : Q.levi →ₗ⁅ℂ⁆ l)
    (ι : X.V →ₗ[ℂ] Z.V) (hι : Function.Injective ι)
    (hρ : ∀ x u, ι (X.action (j x) u) = Z.action x (ι u))
    {v : X.V} (hv : Q.AngularVector b (X.action.comp j) v)
    (hΓ : ∀ x y : Q.levi, F.conjugation.lie x.val = y.val → Γ.lie (j x) = j y)
    (H : X.InvariantHermitianForm Γ) (hp : 0 < (H.toForm v v).re) :
    ∃ t, Q.NeighborFamily k b s (X.action.comp j) t ∧ ∃ i j, (H.toForm (t i j) (t i j)).re < 0 := by
  have hn : v ≠ 0 := by intro he; rw [he] at hp; simp at hp
  obtain ⟨hm,f,hf,he⟩ := Q.submodule_angular_evaluation hd hZ (ρ := X.action.comp j) ι hι hρ hn hv
  letI := Module.compHom X.V (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ X.V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine Q.balanced_negative k hb hi hs ha ha' ho hv hm f hf he
    (realForm H) (real_symm H) hp ?_ ?_
  · intro z
    change (H.toForm v (z • v)).re = (H.toForm v v).re * z.re
    rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.conj_eq_iff_im.mp (H.hermitian.eq v v),
      mul_zero,sub_zero,mul_comm]
  intro l₁ m u w
  change (H.toForm (X.action (j (Q.definiteUnit k (-s) s l₁ m)) u) w).re =
    -(H.toForm u (X.action (j (Q.definiteUnit k s (-s) m l₁)) w)).re
  rw [H.lieInvariant,hΓ _ _ (Q.definite_conjugate k hs l₁ m),map_neg,Complex.neg_re]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
