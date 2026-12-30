import AlgebraicFPP.Symplectic.IntertwiningFold
import AlgebraicFPP.Symplectic.IntertwiningGK
import Mathlib.Data.List.FinRange

/-! Finite multiplicities for products of discrete planes, parity lines
and a residual Harish–Chandra module. -/

noncomputable section
open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity

variable {B g J : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  {r a b : ℕ}
local notation "⊠" => Representations.rationalTensorProduct

/-- The diagonal point on the $i$th discrete plane separates its two
infinite strings. These points and the residual compact group act
trivially on all parity lines. -/
theorem admissible_plane_product
    (X : Fin r → Representations.{0} P)
    (L : Fin a ⊕ Fin b → Representations.{0} P)
    (H : Representations.{0} P)
    (q : J → B →ₐ[ℂ] ℂ) (p : Fin r → B →ₐ[ℂ] ℂ)
    (hH : Admissible (fun j ↦ atPoint (q j) H.coaction))
    (hq : ∀ j i, atPoint (q j) (X i).coaction = LinearMap.id)
    (hp : ∀ i k, k ≠ i → atPoint (p i) (X k).coaction = LinearMap.id)
    (h0 : ∀ i, atPoint (p i) H.coaction = LinearMap.id)
    (ℓ : ∀ u, (L u).V ≃ₗ[ℂ] ℂ)
    (hℓ : ∀ j u, atPoint (q j) (L u).coaction = LinearMap.id)
    (hℓ' : ∀ i u, atPoint (p i) (L u).coaction = LinearMap.id)
    (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (v : ∀ i, Basis (Bool × ℕ) ℂ (X i).V)
    (hv : ∀ i t, atPoint (p i) (X i).coaction (v i t) = planeValue (k i) t • v i t) :
    let Z := (List.ofFn X).foldr ⊠
      ((List.ofFn (fun i : Fin a ↦ L (.inl i))).foldr ⊠
        ((List.ofFn (fun i : Fin b ↦ L (.inr i))).foldr ⊠ H))
    Admissible (fun z ↦ atPoint z Z.coaction) := by
  let U (i : Fin a) := L (.inl i)
  let V (i : Fin b) := L (.inr i)
  let A := ((List.finRange b).map V).foldr ⊠ H
  let T := ((List.finRange a).map U).foldr ⊠ A
  have hA : Admissible (fun j ↦ atPoint (q j) A.coaction) :=
    Admissible.lines (Y := H) (q := q) hH V (List.finRange b)
      (fun i ↦ ℓ (.inr i)) (fun j i ↦ hℓ j (.inr i))
  have hT : Admissible (fun j ↦ atPoint (q j) T.coaction) :=
    Admissible.lines (Y := A) (q := q) hA U (List.finRange a)
      (fun i ↦ ℓ (.inl i)) (fun j i ↦ hℓ j (.inl i))
  have hT' (i : Fin r) : atPoint (p i) T.coaction = LinearMap.id := by
    refine pairTensorFold_atPoint_eq_id (p i) ((List.finRange a).map U) A ?_ ?_
    · intro F hF
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hF
      exact hℓ' i (.inl u)
    · refine pairTensorFold_atPoint_eq_id (p i) ((List.finRange b).map V) H ?_ (h0 i)
      intro F hF
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hF
      exact hℓ' i (.inr u)
  dsimp only
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map]
  exact admissible_tensor_factors X T q p hT hq hp hT' v
    (fun i ↦ planeValue (k i)) (fun i ↦ planeValue_injective (k i) (hk i)) hv
    (List.finRange r) (List.nodup_finRange r)

end ClassicalFPP.CompactMultiplicity
