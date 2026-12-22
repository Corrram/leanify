import GapCongruentSheafPushforwards.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCongruentSheafPushforwards.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCongruentSheafPushforwards "article.tex" using GapCongruentSheafPushforwards.Proofs
