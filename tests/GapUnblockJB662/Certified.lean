import GapUnblockJB662.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB662.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB662 "article.tex" using GapUnblockJB662.Proofs
