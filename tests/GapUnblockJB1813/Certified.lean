import GapUnblockJB1813.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1813.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1813 "article.tex" using GapUnblockJB1813.Proofs
