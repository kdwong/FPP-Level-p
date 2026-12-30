import ClassicalFPP.SectionSevenCentral

/-! Restricting the hypotheses on the variable factors in a long intertwining operator. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open Representation

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem Factors.imp {Φ Ψ : Branches} {A : M →ₗ[ℂ] N}
    (h : Factors Φ A) (hp : ∀ D u, Φ D u → Ψ D u) : Factors Ψ A := by
  induction h with
  | equiv e => exact .equiv e
  | step h =>
    apply Factors.step
    intro x hx
    obtain ⟨D,u,p,q,hd,hx',he⟩ := h x hx
    exact ⟨D,u,p,q,hp D u hd,hx',he⟩
  | comp _ _ h₁ h₂ => exact .comp h₁ h₂

variable {K V W : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ K V}

def LongOperator.restrictActive {η : Representation ℂ K W} {B : M →ₗ[ℂ] N}
    {Φ Ψ sorting : Branches} (F : LongOperator τ η B Φ sorting)
    (hp : ∀ D u, Φ D u → Ψ D u) : LongOperator τ η B Ψ sorting where
  V := F.V
  W := F.W
  L := F.L
  ρ := F.ρ
  σ := F.σ
  A := F.A
  image := F.image
  R := F.R
  R' := F.R'
  source := F.source
  S := F.S
  S' := F.S'
  target := F.target
  C := F.C
  complementary := F.complementary.imp hp
  factorization := F.factorization

variable {r : ℕ} {x : Fin r → ℝ} {I : Finset (Fin r)}
  {Y : Ray → Type} [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]

def Intertwiners.restrictActive {η : ∀ t, Representation ℂ K (Y t)}
    {Φ Ψ sorting : ℝ → Branches} (F : Intertwiners x I τ η Φ sorting)
    (hp : ∀ v D u, Φ v D u → Ψ v D u) : Intertwiners x I τ η Ψ sorting where
  source := F.source
  middle := F.middle
  B := F.B
  internal := F.internal
  operator t := (F.operator t).restrictActive (hp t.val)

end ClassicalFPP.SectionSeven
