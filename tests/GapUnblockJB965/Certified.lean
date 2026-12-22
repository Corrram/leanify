import GapUnblockJB965.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB965.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB965 "article.tex" using GapUnblockJB965.Proofs
