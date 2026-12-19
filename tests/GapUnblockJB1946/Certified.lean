import GapUnblockJB1946.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1946.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1946 "article.tex" using GapUnblockJB1946.Proofs
