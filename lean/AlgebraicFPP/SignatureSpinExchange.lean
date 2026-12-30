import AlgebraicFPP.SpinSignChange
import AlgebraicFPP.SpinSignedWeights

/-! The Clifford neighbour on the longer orthogonal row, in the same real coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

open SectionSeven.Axes
variable {n c : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (z w : ℂ)

local notation "T₀" => signatureToralUnit P hθ D hD

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)

theorem signature_spin_exchange_left
    (u : Fin n ≃ Row₁) (v : Fin c ≃ Row₂)
    (h : RealizesSigns F G z w (signatureToralPlane (.first u v))
      (fun i ↦ spinRows (e₀) α β ((T₀) i)))
    {x : Fin a → ℤ} (hx : CliffordRow ε α x) :
    RealizesSigns F G (-z) w (signatureToralPlane (.first u v))
      (fun i ↦ shiftedRows (e₀) (x) (fun j ↦ β j) ((T₀) i)) := by
  let r : RealFrame Row₁ Row₂ n c := .first u v
  rcases hx with ⟨h₁,rfl⟩ | ⟨_,i,_,hi,rfl⟩
  · let t : Fin ε := ⟨0,by omega⟩
    let k := u.symm (.inl t)
    have hk : r.axis (.inl k) = .inl (.inl t) := by
      change Sum.inl (u (u.symm (.inl t))) = _
      rw [Equiv.apply_symm_apply]
    apply h.spare_axis k
    intro i
    have h₀ := (signatureToralPlane_exists r i).choose_spec
    constructor
    · intro he
      have e := hk.symm.trans ((congrArg r.axis he).trans h₀.1)
      cases i <;> simp [signaturePlaneStart] at e
    · intro he
      have e := hk.symm.trans ((congrArg r.axis he).trans h₀.2)
      cases i <;> simp [signaturePlaneEnd] at e
  · let k := u.symm (.inr (.inr i))
    have hk : planeStart (signatureToralPlane r (.inl i)) = Sum.inl k := by
      apply r.axis.injective
      refine (signatureToralPlane_exists r (.inl i)).choose_spec.1.trans ?_
      change Sum.inl (.inr (.inr i)) = Sum.inl (u (u.symm (.inr (.inr i))))
      rw [Equiv.apply_symm_apply]
    exact h.exchange_axis (fun _ _ h ↦ signatureToralPlane_separate r h)
      (.inl i) k hk (spinRows_left_reversal P hθ D hD s α β i hi)

theorem signature_spin_exchange_right
    (u : Fin n ≃ Row₂) (v : Fin c ≃ Row₁)
    (h : RealizesSigns F G z w (signatureToralPlane (.second u v))
      (fun i ↦ spinRows (e₀) α β ((T₀) i)))
    {x : Fin b → ℤ} (hx : CliffordRow δ β x) :
    RealizesSigns F G (-z) w (signatureToralPlane (.second u v))
      (fun i ↦ shiftedRows (e₀) (fun j ↦ α j) (x) ((T₀) i)) := by
  let r : RealFrame Row₁ Row₂ n c := .second u v
  rcases hx with ⟨h₁,rfl⟩ | ⟨_,i,_,hi,rfl⟩
  · let t : Fin δ := ⟨0,by omega⟩
    let k := u.symm (.inl t)
    have hk : r.axis (.inl k) = .inr (.inl t) := by
      change Sum.inr (u (u.symm (.inl t))) = _
      rw [Equiv.apply_symm_apply]
    apply h.spare_axis k
    intro i
    have h₀ := (signatureToralPlane_exists r i).choose_spec
    constructor
    · intro he
      have e := hk.symm.trans ((congrArg r.axis he).trans h₀.1)
      cases i <;> simp [signaturePlaneStart] at e
    · intro he
      have e := hk.symm.trans ((congrArg r.axis he).trans h₀.2)
      cases i <;> simp [signaturePlaneEnd] at e
  · let k := u.symm (.inr (.inr i))
    have hk : planeStart (signatureToralPlane r (.inr i)) = Sum.inl k := by
      apply r.axis.injective
      refine (signatureToralPlane_exists r (.inr i)).choose_spec.1.trans ?_
      change Sum.inr (.inr (.inr i)) = Sum.inr (u (u.symm (.inr (.inr i))))
      rw [Equiv.apply_symm_apply]
    exact h.exchange_axis (fun _ _ h ↦ signatureToralPlane_separate r h)
      (.inr i) k hk (spinRows_right_reversal P hθ D hD s α β i hi)

end ClassicalFPP.SectionSix
