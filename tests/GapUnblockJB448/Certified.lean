import GapUnblockJB448.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB448.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB448 "article.tex" using GapUnblockJB448.Proofs
