import GapUnblockJB1665.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1665.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1665 "article.tex" using GapUnblockJB1665.Proofs
