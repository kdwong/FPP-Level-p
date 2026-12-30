import AlgebraicFPP.Symplectic.SymplecticLinePermutation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct

/-! A compact normalizing element for every reordering of the quaternionic lines. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
variable (s m : ℕ)
local notation "Sp[" n "]" => Matrix.symplecticGroup (Fin n) ℂ
local notation "M₀" => ((Fin s → Sp[1]) × Sp[m])
local notation "K₀" => (Sp[s+m] × Sp[s])
local notation "𝓁" => symplecticLineProduct (Fin s) ℂ
local notation "ι₀" => quaternionicOrdinaryCompactProductHom s m ℂ

def lineReordering (π : Equiv.Perm (Fin s)) : Equiv.Perm (M₀) where
  toFun g := (g.1 ∘ π.symm,g.2)
  invFun g := (g.1 ∘ π,g.2)
  left_inv g := by simp [Function.comp_def]
  right_inv g := by simp [Function.comp_def]

private def pairedProduct : (Sp[s] × Sp[m]) →* K₀ :=
  ((symplecticReindex finSumFinEquiv).toMonoidHom.comp symplecticDirectSum).prod
    ((symplecticSignConjugation (Fin s) ℂ).toMonoidHom.comp (MonoidHom.fst _ _))

def compactLinePermutation (π : Equiv.Perm (Fin s)) : K₀ :=
  pairedProduct s m (pairedPermutation ℂ π,1)

/-- The reordering on the inducing compact group is implemented by
the same permutation on both sets of quaternionic coordinates. -/
theorem compactLinePermutation_mul (π : Equiv.Perm (Fin s)) (g : M₀) :
    compactLinePermutation s m π * (ι₀) g =
      (ι₀) (lineReordering s m π g) * compactLinePermutation s m π := by
  let f := pairedProduct s m
  let p : Sp[s] × Sp[m] := (pairedPermutation ℂ π,1)
  change f p * f ((𝓁) g.1,g.2) = f ((𝓁) (g.1 ∘ π.symm),g.2) * f p
  rw [← map_mul,← map_mul]
  apply congrArg f
  exact Prod.ext (pairedPermutation_lines ℂ π g.1) ((one_mul g.2).trans (mul_one g.2).symm)

end ClassicalFPP.SectionFive
