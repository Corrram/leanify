import GapUnblockJB1371.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1371.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1371 "article.tex" using GapUnblockJB1371.Proofs
