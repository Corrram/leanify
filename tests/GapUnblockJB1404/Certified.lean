import GapUnblockJB1404.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1404.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1404 "article.tex" using GapUnblockJB1404.Proofs
