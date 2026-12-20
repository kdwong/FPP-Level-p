import ClassicalFPP.SectionFourCentralThetaRoot
import ClassicalFPP.SectionFourOriginalRadicalTheta
import ClassicalFPP.InvolutiveRootHalfSum

/-! Root selection in the actual original radical of the central datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "P" => originalSymplecticCartanPair n

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The root involution on the actual common Cartan. -/
noncomputable def centralOriginalThetaRoot : Equiv.Perm (G).cartan.root :=
  Classical.choose (centralOriginal_exists_thetaRoot s hs hpos μ hμ hlen hform)

theorem centralOriginalThetaRoot_weight (β : (G).cartan.root) (H : (G).cartan) :
    (centralOriginalThetaRoot s hs hpos μ hμ hlen hform β).1 H =
      β.1 ((G).thetaCartan H) :=
  (Classical.choose_spec
    (centralOriginal_exists_thetaRoot s hs hpos μ hμ hlen hform)).1 β H

theorem centralOriginalThetaRoot_involutive :
    Function.Involutive (centralOriginalThetaRoot s hs hpos μ hμ hlen hform) :=
  (Classical.choose_spec
    (centralOriginal_exists_thetaRoot s hs hpos μ hμ hlen hform)).2.1

theorem centralOriginalThetaRoot_space (β : (G).cartan.root) (x : g) :
    x ∈ rootSpace (G).cartan (β.1 : (G).cartan → ℂ) ↔
      (P).theta.toLinearMap.baseChange ℂ x ∈
        rootSpace (G).cartan
          ((centralOriginalThetaRoot s hs hpos μ hμ hlen hform β).1 : (G).cartan → ℂ) :=
  (Classical.choose_spec
    (centralOriginal_exists_thetaRoot s hs hpos μ hμ hlen hform)).2.2 β x

/-- The original radical root spaces are invariant as a set under the
involution of the actual common Cartan. -/
theorem centralOriginalRadicalRoot_theta_invariant (β : (G).cartan.root) :
    (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule ↔
      (rootSpace (G).cartan
        ((centralOriginalThetaRoot s hs hpos μ hμ hlen hform β).1 :
          (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule := by
  let σ := centralOriginalThetaRoot s hs hpos μ hμ hlen hform
  have hσ := centralOriginalThetaRoot_involutive s hs hpos μ hμ hlen hform
  have ht := centralOriginalThetaRoot_space s hs hpos μ hμ hlen hform
  have hr (x : g) :
      (P).theta.toLinearMap.baseChange ℂ x ∈ (R).u ↔ x ∈ (R).u := by
    exact originalGradedRadical_theta_stable n (signedContent μ) x
  constructor
  · intro h x hx
    have hx' :
        (P).theta.toLinearMap.baseChange ℂ x ∈
          rootSpace (G).cartan (β.1 : (G).cartan → ℂ) := by
      have := (ht (σ β) x).mp hx
      change (P).theta.toLinearMap.baseChange ℂ x ∈
        rootSpace (G).cartan ((σ (σ β)).1 : (G).cartan → ℂ) at this
      rw [hσ β] at this
      exact this
    exact (hr x).mp (h hx')
  · intro h x hx
    have hx' := (ht β x).mp hx
    exact (hr x).mp (h hx')

/-- One root from each nonimaginary pair occurring in the original
positive radical. The choice is made once for the actual common Cartan. -/
noncomputable def centralOriginalHalfRootChoice : Finset (G).cartan.root := by
  letI : LinearOrder (G).cartan.root := linearOrderOfSTO WellOrderingRel
  exact involutivePairChoice
    (centralOriginalThetaRoot s hs hpos μ hμ hlen hform)
    {β | (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule}

theorem centralOriginalHalfRootChoice_mem (β : (G).cartan.root)
    (hβ : β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform) :
    (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule ∧
      centralOriginalThetaRoot s hs hpos μ hμ hlen hform β ≠ β := by
  letI : LinearOrder (G).cartan.root := linearOrderOfSTO WellOrderingRel
  have hm := (involutivePairChoice_mem
    (centralOriginalThetaRoot s hs hpos μ hμ hlen hform)
    {β | (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule}
    β).mp hβ
  exact ⟨hm.1, (ne_of_lt hm.2).symm⟩

theorem centralOriginalHalfRootChoice_exact (β : (G).cartan.root)
    (hβ : (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤
      (R).u.toSubmodule)
    (hβne : centralOriginalThetaRoot s hs hpos μ hμ hlen hform β ≠ β) :
    β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform ↔
      centralOriginalThetaRoot s hs hpos μ hμ hlen hform β ∉
        centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform := by
  letI : LinearOrder (G).cartan.root := linearOrderOfSTO WellOrderingRel
  exact involutivePairChoice_exact
    (centralOriginalThetaRoot s hs hpos μ hμ hlen hform)
    {β | (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤ (R).u.toSubmodule}
    (centralOriginalThetaRoot_involutive s hs hpos μ hμ hlen hform)
    (fun β => centralOriginalRadicalRoot_theta_invariant
      s hs hpos μ hμ hlen hform β)
    β hβ hβne

/-- On a Cartan direction fixed by the original involution, the selected
nonimaginary roots contribute half the sum over both members of every pair. -/
theorem centralOriginalHalfRootChoice_compact_half_sum
    (H : (G).cartan) (hH : (G).thetaCartan H = H) :
    (2 : ℂ) * ∑ β ∈ centralOriginalHalfRootChoice s hs hpos μ hμ hlen hform,
        β.1 H =
      ∑ β ∈ involutiveNonfixed
        (centralOriginalThetaRoot s hs hpos μ hμ hlen hform)
        {β | (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤
          (R).u.toSubmodule}, β.1 H := by
  letI : LinearOrder (G).cartan.root := linearOrderOfSTO WellOrderingRel
  exact involutivePairChoice_half_sum
    (centralOriginalThetaRoot s hs hpos μ hμ hlen hform)
    {β | (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule ≤
      (R).u.toSubmodule}
    (centralOriginalThetaRoot_involutive s hs hpos μ hμ hlen hform)
    (fun β => centralOriginalRadicalRoot_theta_invariant
      s hs hpos μ hμ hlen hform β)
    (fun β => β.1 H)
    (fun β => by rw [centralOriginalThetaRoot_weight, hH])

end ClassicalFPP.SectionFour
