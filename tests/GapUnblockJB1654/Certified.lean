import GapUnblockJB1654.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1654.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1654 "article.tex" using GapUnblockJB1654.Proofs
