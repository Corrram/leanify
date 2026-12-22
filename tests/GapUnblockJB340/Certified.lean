import GapUnblockJB340.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB340.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB340 "article.tex" using GapUnblockJB340.Proofs
