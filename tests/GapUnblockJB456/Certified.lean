import GapUnblockJB456.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB456.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB456 "article.tex" using GapUnblockJB456.Proofs
