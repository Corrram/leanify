import GapPushoutCoconePastingLaws.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutCoconePastingLaws.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutCoconePastingLaws "article.tex" using GapPushoutCoconePastingLaws.Proofs
