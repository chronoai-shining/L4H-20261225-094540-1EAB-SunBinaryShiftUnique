import UniqueTarget
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

namespace SunShift

abbrev Quad := Nat × Nat × Nat × Nat

def offset (z w : Nat) : Nat := z ^ 2 + 11 * 16 ^ w

def completeSquare (n x z w : Nat) : Nat :=
  Nat.sqrt ((60 * n - (60 * x ^ 4 + offset z w)) / 60)

def triples (n : Nat) : List ((Nat × Nat) × Nat) :=
  ((List.range (Nat.sqrt (Nat.sqrt n) + 1)) ×ˢ
    (List.range (Nat.sqrt (60 * n) + 1))) ×ˢ (List.range 2)

def toQuad (n : Nat) (p : (Nat × Nat) × Nat) : Quad :=
  (p.1.1, completeSquare n p.1.1 p.1.2 p.2, p.1.2, p.2)

def check (n : Nat) (p : (Nat × Nat) × Nat) : Bool :=
  decide (60 * n =
    60 * (p.1.1 ^ 4 + (completeSquare n p.1.1 p.1.2 p.2) ^ 2) + offset p.1.2 p.2)

def entries (n : Nat) : List Quad :=
  ((triples n).filter (check n)).map (toQuad n)

theorem toQuad_injective (n : Nat) : Function.Injective (toQuad n) := by
  rintro ⟨⟨x,z⟩,w⟩ ⟨⟨x',z'⟩,w'⟩ h
  simp only [toQuad, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1,h.2.2.1⟩,h.2.2.2⟩

theorem entries_nodup (n : Nat) : (entries n).Nodup := by
  exact ((List.Nodup.product (List.Nodup.product List.nodup_range
    List.nodup_range) List.nodup_range).filter (check n)).map (toQuad_injective n)

theorem mem_entries (n : Nat) (u : Quad) : u ∈ entries n ↔ sunPair n u := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,z⟩,w⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨bounds, equation⟩ := List.mem_filter.mp hp
    have hw := List.mem_range.mp ((List.mem_product.mp bounds).2)
    change (w = 0 ∨ w = 1) ∧
      60 * n = 60 * (x ^ 4 + (completeSquare n x z w) ^ 2) + z ^ 2 + 11 * 16 ^ w
    refine ⟨by omega, ?_⟩
    simpa only [offset, Nat.add_assoc] using of_decide_eq_true equation
  · rcases u with ⟨x,y,z,w⟩
    rintro ⟨hw, equation⟩
    change 60 * n = 60 * (x ^ 4 + y ^ 2) + z ^ 2 + 11 * 16 ^ w at equation
    have hx : x ≤ Nat.sqrt (Nat.sqrt n) := by
      apply Nat.le_sqrt'.mpr
      apply Nat.le_sqrt'.mpr
      rw [show (x ^ 2) ^ 2 = x ^ 4 by rw [← Nat.pow_mul]]
      omega
    have hz : z ≤ Nat.sqrt (60 * n) := Nat.le_sqrt'.mpr (by omega)
    have hy : completeSquare n x z w = y := by
      have residual : (60 * n - (60 * x ^ 4 + offset z w)) / 60 = y ^ 2 := by
        unfold offset
        omega
      exact (congrArg Nat.sqrt residual).trans (Nat.sqrt_eq' y)
    refine List.mem_map.mpr ⟨((x,z),w), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [triples,List.mem_product,List.mem_range]
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · apply decide_eq_true
      simpa only [hy, offset, Nat.add_assoc] using equation
    · simp [toQuad,hy]

end SunShift
