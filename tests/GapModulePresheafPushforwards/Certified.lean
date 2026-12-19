import GapModulePresheafPushforwards.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModulePresheafPushforwards.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModulePresheafPushforwards "article.tex" using GapModulePresheafPushforwards.Proofs
