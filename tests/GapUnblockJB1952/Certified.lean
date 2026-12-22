import GapUnblockJB1952.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1952.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1952 "article.tex" using GapUnblockJB1952.Proofs
