import GapUnblockJB1916.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1916.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1916 "article.tex" using GapUnblockJB1916.Proofs
