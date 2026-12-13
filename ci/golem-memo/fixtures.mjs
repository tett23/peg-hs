import {mkdirSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';

const directory = process.argv[2];
mkdirSync(directory, {recursive: true});
const heading = '# 計測の章\n\n';
const paragraph = '日本語の段落を組む。[= 1 + 2] を含む。\n\n';
for (const size of [10_000, 100_000, 1_000_000]) {
  const left = size - heading.length;
  const normal = heading + paragraph.repeat(Math.floor(left / paragraph.length)) + '文'.repeat(left % paragraph.length);
  const middle = normal.indexOf('日本語', Math.floor(size / 2));
  const edited = normal.slice(0, middle) + '原' + normal.slice(middle + 1);
  const closing = normal.indexOf(']', middle);
  const error = normal.slice(0, closing) + '文' + normal.slice(closing + 1);
  for (const [name, text] of Object.entries({normal, edited, error})) {
    if ([...text].length !== size || middle < 0 || closing < 0) throw new Error('bad fixture');
    writeFileSync(join(directory, size + '-' + name + '.gm'), text);
  }
}
writeFileSync(join(directory, 'editing-eof.gm'), heading + paragraph + '日本語の段落を組む。[= 1 + (2');
