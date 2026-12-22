import GapUnblockJB581.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB581.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB581 "article.tex" using GapUnblockJB581.Proofs
