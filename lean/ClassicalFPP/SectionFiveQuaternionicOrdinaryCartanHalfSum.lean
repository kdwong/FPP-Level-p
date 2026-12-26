import ClassicalFPP.SectionFiveQuaternionicOrdinaryChamber
import ClassicalFPP.SymplecticCartanHalfSum
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Data.Fin.Rev

/-! The full type-C half-sum in the prescribed quaternionic ordinary chamber. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "N" => m + 2 * s
local notation "b" => minusculeFullWeightBasis (I := A)
local notation "a" => quaternionicOrdinaryChamberCoordinates s m
local notation "c" => quaternionicOrdinaryChamberMagnitudes s m

private def residualSign : A → ℂˣ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)

/-- The defining weight basis with the residual coordinates reversed. -/
def quaternionicOrdinaryCanonicalChamberBasis : Basis A ℂ (Module.Dual ℂ (minusculeCartan (I := A))) :=
  (b).unitsSMul (residualSign s m)

private def residualFlip : Equiv.Perm (A ⊕ A) :=
  Function.Involutive.toPerm
    (fun u ↦ match u with
      | .inl (.inl i) => .inr (.inl i)
      | .inl (.inr i) => .inl (.inr i)
      | .inr (.inl i) => .inl (.inl i)
      | .inr (.inr i) => .inr (.inr i))
    (by rintro ((i | i) | (i | i)) <;> rfl)

private theorem residualFlip_twice (u : A ⊕ A) :
    residualFlip s m (residualFlip s m u) = u := by
  rcases u with (i | i) | (i | i) <;> rfl

private theorem signed_basis_flip (u : A ⊕ A) :
    signedCoordinateVector (quaternionicOrdinaryCanonicalChamberBasis s m) u =
      signedCoordinateVector b (residualFlip s m u) := by
  rcases u with (i | i) | (i | i) <;>
    simp [quaternionicOrdinaryCanonicalChamberBasis, Basis.unitsSMul_apply,
      residualSign, signedCoordinateVector, residualFlip]

private theorem chamber_coordinateRoots :
    symplecticCoordinateRoots (quaternionicOrdinaryCanonicalChamberBasis s m) =
      symplecticCoordinateRoots b := by
  ext x
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨residualFlip s m u, residualFlip s m v, (residualFlip s m).injective.ne huv,
      by rw [signed_basis_flip, signed_basis_flip]⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨residualFlip s m u, residualFlip s m v, (residualFlip s m).injective.ne huv,
      by rw [signed_basis_flip, signed_basis_flip, residualFlip_twice, residualFlip_twice]⟩

private def magnitudeIndex (i : A) : Fin N :=
  ⟨c i - 1, by
    have hp := quaternionicOrdinaryChamberMagnitudes_positive s m i
    rcases i with i | (i | i) <;>
      simp only [quaternionicOrdinaryChamberMagnitudes, Sum.elim_inl, Sum.elim_inr] at hp ⊢ <;>
      have hi := i.isLt <;> omega⟩

private theorem magnitudeIndex_value (i : A) : (magnitudeIndex s m i).val + 1 = c i := by
  have hp := quaternionicOrdinaryChamberMagnitudes_positive s m i
  change c i - 1 + 1 = c i
  omega

private def magnitudeEquiv : A ≃ Fin N := Equiv.ofBijective (magnitudeIndex s m)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j hij
    apply quaternionicOrdinaryChamberMagnitudes_injective s m
    have hv := congrArg Fin.val hij
    have hi := magnitudeIndex_value s m i
    have hj := magnitudeIndex_value s m j
    omega, by simp; omega⟩)

/-- The original canonical Cartan element with the fixed regular defining diagonal. -/
def quaternionicOrdinaryCanonicalChamberElement : minusculeCartan (I := A) :=
  minusculeCartanEquiv.symm (fun i ↦ (a i : ℂ))

private theorem chamber_basis_evaluation (i : A) :
    quaternionicOrdinaryCanonicalChamberBasis s m i
      (quaternionicOrdinaryCanonicalChamberElement s m) = (c i : ℂ) := by
  have hb (j : A) : b j (quaternionicOrdinaryCanonicalChamberElement s m) = (a j : ℂ) := by
    rw [minusculeFullWeightBasis_eval]
    change minusculeCartanEquiv (quaternionicOrdinaryCanonicalChamberElement s m) j = _
    exact congrFun (minusculeCartanEquiv.apply_symm_apply _) j
  rcases i with i | i <;>
    simp [quaternionicOrdinaryCanonicalChamberBasis, Basis.unitsSMul_apply,
      residualSign, hb, quaternionicOrdinaryChamberCoordinates]

/-- The full positive-root half-sum has coefficient -(j+1) on each
residual defining coordinate and m+2i+1,m+2i+2 on each quaternionic pair.
This is the existing ordered type-C half-sum theorem in the signed basis. -/
theorem quaternionicOrdinaryCanonicalChamber_rho :
    cartanRootHalfSum (minusculeCartan (I := A))
      (fun α ↦ 0 < (α.val (quaternionicOrdinaryCanonicalChamberElement s m)).re) =
        ∑ i : A, (a i : ℂ) • b i := by
  classical
  let B := quaternionicOrdinaryCanonicalChamberBasis s m
  let T := quaternionicOrdinaryCanonicalChamberElement s m
  let e : Fin N ≃ A := Fin.revPerm.trans (magnitudeEquiv s m).symm
  have he (i : Fin N) : c (e i) = N - i.val := by
    have h := magnitudeIndex_value s m (e i)
    have hv : (magnitudeIndex s m (e i)).val = i.rev.val := by
      change ((magnitudeEquiv s m) ((magnitudeEquiv s m).symm (Fin.revPerm i))).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hv] at h
    simp only [Fin.val_rev] at h
    omega
  have heval (i : Fin N) : (B (e i) T).re = (N : ℝ) - i.val := by
    rw [chamber_basis_evaluation, Complex.natCast_re]
    simp only [he, Nat.cast_sub (by omega : i.val ≤ N), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have horder : StrictAnti (fun i : Fin N ↦ (B (e i) T).re) := by
    intro i j hij
    change (B (e j) T).re < (B (e i) T).re
    rw [heval, heval]
    exact sub_lt_sub_left (by exact_mod_cast hij) _
  have hpos (i : A) : 0 < (B i T).re := by
    rw [chamber_basis_evaluation, Complex.natCast_re]
    exact_mod_cast quaternionicOrdinaryChamberMagnitudes_positive s m i
  have hroots : Set.range (fun α : (minusculeCartan (I := A)).root ↦ α.val.toLinear) =
      symplecticCoordinateRoots B :=
    (minuscule_rootSystem_range (I := A)).trans (chamber_coordinateRoots s m).symm
  rw [symplectic_cartanRootHalfSum_ordered _ B hroots e T horder hpos]
  have hcoef (i : Fin N) : ((m + 2 * s : ℕ) : ℂ) - i.val = (c (e i) : ℂ) := by
    simp only [he, Nat.cast_sub (by omega : i.val ≤ N), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [hcoef]
  have hreindex := e.sum_comp (fun i : A ↦ (c i : ℂ) • B i)
  change (∑ i : Fin N, (c (e i) : ℂ) • B (e i)) = ∑ i : A, (a i : ℂ) • b i
  rw [hreindex]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with i | i <;>
    simp [B, quaternionicOrdinaryCanonicalChamberBasis, Basis.unitsSMul_apply,
      residualSign, quaternionicOrdinaryChamberCoordinates, smul_smul]

end ClassicalFPP.SectionFive
