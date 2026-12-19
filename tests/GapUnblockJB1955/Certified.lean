import GapUnblockJB1955.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1955.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1955 "article.tex" using GapUnblockJB1955.Proofs
