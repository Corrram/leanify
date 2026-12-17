import GapUnblockJB148.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB148.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB148 "article.tex" using GapUnblockJB148.Proofs
