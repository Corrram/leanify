import GapUnblockJB559.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB559.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB559 "article.tex" using GapUnblockJB559.Proofs
