import GapUnblockJB1948.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1948.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1948 "article.tex" using GapUnblockJB1948.Proofs
