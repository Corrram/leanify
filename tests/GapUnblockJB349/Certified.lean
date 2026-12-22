import GapUnblockJB349.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB349.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB349 "article.tex" using GapUnblockJB349.Proofs
