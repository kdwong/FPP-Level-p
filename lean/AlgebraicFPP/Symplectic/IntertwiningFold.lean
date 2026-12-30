import AlgebraicFPP.Symplectic.IntertwiningTensor
import AlgebraicFPP.Symplectic.IntertwiningPoints
import ClassicalFPP.PairTensorFactorAction

/-! Admissibility of a tensor product with finitely many independent
circle actions and an admissible residual factor. -/

noncomputable section

open ClassicalFPP.RationalComodule
open Module
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity

variable {B g I J L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

local notation "Pt" => B →ₐ[ℂ] ℂ

/-- Tensoring with one-dimensional representations trivial on the test
points preserves finite multiplicities on those points. -/
theorem Admissible.lines
    {Y : Representations.{0} P} {q : J → B →ₐ[ℂ] ℂ}
    (hY : Admissible (fun j ↦ atPoint (q j) Y.coaction))
    (X : I → Representations.{0} P) (s : List I) (e : ∀ i, (X i).V ≃ₗ[ℂ] ℂ)
    (hq : ∀ j i, atPoint (q j) (X i).coaction = LinearMap.id) :
    Admissible (fun j ↦ atPoint (q j)
      ((s.map X).foldr Representations.rationalTensorProduct Y).coaction) := by
  induction s with
  | nil => exact hY
  | cons i s ih =>
    let T := (s.map X).foldr Representations.rationalTensorProduct Y
    let E := (TensorProduct.congr (e i) (LinearEquiv.refl ℂ T.V)).trans (TensorProduct.lid ℂ T.V)
    refine ih.of_inclusion _ E.toLinearMap E.injective (fun j ↦ ⟨j, ?_⟩)
    change ∀ v : (X i).V ⊗[ℂ] T.V,
      E (atPoint (q j) ((X i).rationalTensorProduct T).coaction v) =
        atPoint (q j) T.coaction (E v)
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [pairTensor_atPoint_tmul, hq]
      simp only [E, LinearMap.id_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.lid_tmul, map_smul]

/-- Suppose each of a finite collection of tensor factors has a basis
separated by an operator acting on this factor alone. The remaining
factor is admissible for a family of points acting trivially on all those
bases. Then the entire tensor product has finite compact multiplicities. -/
theorem admissible_tensor_factors
    (X : I → Representations.{0} P) (Y : Representations.{0} P)
    (q : J → B →ₐ[ℂ] ℂ) (p : I → B →ₐ[ℂ] ℂ)
    (hY : Admissible (fun j ↦ atPoint (q j) Y.coaction))
    (hq : ∀ j i, atPoint (q j) (X i).coaction = LinearMap.id)
    (hp : ∀ i k, k ≠ i → atPoint (p i) (X k).coaction = LinearMap.id)
    (h0 : ∀ i, atPoint (p i) Y.coaction = LinearMap.id)
    (b : ∀ i, Basis L ℂ (X i).V) (w : I → L → ℂ)
    (hw : ∀ i, Function.Injective (w i))
    (hb : ∀ i l, atPoint (p i) (X i).coaction (b i l) = w i l • b i l)
    (s : List I) (hs : s.Nodup) :
    let Z := (s.map X).foldr Representations.rationalTensorProduct Y
    Admissible (fun x ↦ atPoint x Z.coaction) := by
  classical
  let T (l : List I) := (l.map X).foldr Representations.rationalTensorProduct Y
  let pts (l : List I) : (J ⊕ {i // i ∈ l}) → Pt := Sum.elim q (fun i ↦ p i.val)
  let ops (l : List I) := fun x ↦ atPoint (pts l x) (T l).coaction
  suffices aux : Admissible (ops s) by
    exact aux.of_inclusion _ LinearMap.id Function.injective_id fun t ↦ ⟨pts s t, fun _ ↦ rfl⟩
  induction s with
  | nil =>
    exact hY.of_inclusion _ LinearMap.id Function.injective_id fun j ↦ ⟨.inl j, fun _ ↦ rfl⟩
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    have htail : atPoint (p i) (T s).coaction = LinearMap.id := by
      refine pairTensorFold_atPoint_eq_id (p i) (s.map X) Y ?_ (h0 i)
      intro F hF
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hF
      exact hp i k (fun e ↦ hi (e ▸ hk))
    have hstep (t : J ⊕ {k // k ∈ i :: s}) :
        ops (i :: s) t = TensorProduct.map (atPoint (pts (i :: s) t) (X i).coaction)
          (atPoint (pts (i :: s) t) (T s).coaction) :=
      pairTensor_atPoint (pts (i :: s) t) (X i) (T s)
    refine (ih hs).tensor (ops (i :: s)) (b i) (w i) (hw i) _ (hb i)
      (.inr ⟨i, List.mem_cons_self⟩) ?_ ?_
    · exact (hstep _).trans (congrArg (TensorProduct.map (atPoint (p i) (X i).coaction)) htail)
    · rintro (j | ⟨k, hk⟩)
      · refine ⟨.inl j, (hstep _).trans ?_⟩
        exact congrArg (fun a ↦ TensorProduct.map a (atPoint (q j) (T s).coaction)) (hq j i)
      · refine ⟨.inr ⟨k, List.mem_cons_of_mem i hk⟩, (hstep _).trans ?_⟩
        exact congrArg (fun a ↦ TensorProduct.map a (atPoint (p k) (T s).coaction))
          (hp k i (fun e ↦ hi (e.symm ▸ hk)))

end ClassicalFPP.CompactMultiplicity
