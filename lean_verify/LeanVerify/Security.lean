import LeanVerify.Invariants
namespace LeanVerify
theorem uzbekistan_sovereign_ai_paused_fail_closed (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hP : st.paused = true) : uzbekistan_sovereign_aiExecute st n c sig = none := by
  simp [uzbekistan_sovereign_aiExecute, hP]

theorem uzbekistan_sovereign_ai_bad_sig_fail_closed (st : NodeGuardState) (n c : Nat) :
    uzbekistan_sovereign_aiExecute st n c false = none := by
  simp [uzbekistan_sovereign_aiExecute]

theorem uzbekistan_sovereign_ai_replay_rejected (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hSeen : st.usedNonces.contains n = true) : uzbekistan_sovereign_aiExecute st n c sig = none := by
  unfold uzbekistan_sovereign_aiExecute
  rw [hSeen]
  simp
end LeanVerify
