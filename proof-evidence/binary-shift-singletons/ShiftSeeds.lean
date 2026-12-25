import ShiftEnumerator

namespace SunShift

theorem entries_1 : entries 1 = [(0,0,7,0)] := by decide +kernel
theorem entries_71 : entries 71 = [(0,2,62,1)] := by decide +kernel
theorem entries_78 : entries 78 = [(2,5,47,0)] := by decide +kernel
theorem entries_247 : entries 247 = [(3,3,97,0)] := by decide +kernel
theorem entries_542 : entries 542 = [(3,21,32,1)] := by decide +kernel
theorem entries_1258 : entries 1258 = [(2,15,247,0)] := by decide +kernel
theorem entries_1907 : entries 1907 = [(0,0,338,1)] := by decide +kernel
theorem entries_5225 : entries 5225 = [(5,58,272,1)] := by decide +kernel
theorem entries_19798 : entries 19798 = [(1,137,248,1)] := by decide +kernel

theorem exists_unique_of_entries_eq_singleton {n : Nat} {u : Quad} (h : entries n = [u]) :
    ∃ t : Quad, sunPair n t ∧ ∀ v : Quad, sunPair n v → v = t := by
  refine ⟨u, (mem_entries n u).1 (by rw [h]; simp), ?_⟩
  intro v valid
  have member := (mem_entries n v).2 valid
  simpa [h] using member

theorem unique_at_named_indices {n : Nat}
    (listed : n ∈ ([1,71,78,247,542,1258,1907,5225,19798] : List Nat)) :
    ∃ t : Quad, sunPair n t ∧ ∀ v : Quad, sunPair n v → v = t := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_unique_of_entries_eq_singleton entries_1
  · exact exists_unique_of_entries_eq_singleton entries_71
  · exact exists_unique_of_entries_eq_singleton entries_78
  · exact exists_unique_of_entries_eq_singleton entries_247
  · exact exists_unique_of_entries_eq_singleton entries_542
  · exact exists_unique_of_entries_eq_singleton entries_1258
  · exact exists_unique_of_entries_eq_singleton entries_1907
  · exact exists_unique_of_entries_eq_singleton entries_5225
  · exact exists_unique_of_entries_eq_singleton entries_19798

end SunShift
