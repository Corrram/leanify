import GapMonoMeetFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoMeetFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoMeetFactorizations "article.tex" using GapMonoMeetFactorizations.Proofs
