# Writes the multiplication table of SmallGroup(27,3) to tables.txt.
# Line format: [ 27, 3 ] followed by the table; entry (i,j) is the position of el[i]*el[j] in el = Elements(G).
out := OutputTextFile("tables.txt", false);
SetPrintFormattingStatus(out, false);
G := SmallGroup(27, 3);
el := Elements(G);
AppendTo(out, [27, 3], List(el, a -> List(el, b -> Position(el, a * b))), "\n");
CloseStream(out);
QUIT;
