import GapUnblockJB733.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB733.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB733 "article.tex" using GapUnblockJB733.Proofs
