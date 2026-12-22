import GapUnblockJB413.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB413.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB413 "article.tex" using GapUnblockJB413.Proofs
