import LeanVerify.Transitions
namespace LeanVerify
def uzbekistan_sovereign_aiWithinQuota (st : NodeGuardState) : Prop :=
  st.spent <= uzbekistan_sovereign_aiQuotaCap
end LeanVerify
