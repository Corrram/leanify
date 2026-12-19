import GapUnblockJB1774.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1774.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1774 "article.tex" using GapUnblockJB1774.Proofs
